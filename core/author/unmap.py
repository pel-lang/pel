from verify import Rejected


def test(platform, site):
    if site.width not in (1, 2, 4, 8):
        raise Rejected("expected a page width of 1, 2, 4 or 8 bytes")
    if not (8 <= site.status < 32768 and 0 <= site.slot < 32768):
        raise Rejected("use stack offsets encodable as 8-byte loads and stores")
    if site.status + 16 > site.slot:
        raise Rejected("the saved address must follow the result area on the stack")
    if site.status % 8 or site.slot % 8:
        raise Rejected("page stack offsets must be word aligned")
    cap = (1 << 63) // site.width
    both = "T" if site.action == "unmap_value" else "F"
    tail = site.gate + (16 if platform == "linux" else 12)
    return (
        f"{platform}_unmap {both} {site.width} {cap} {site.slot} {site.status} "
        f"{site.gate} {tail} {site.span(platform)}"
    )


def generate(name, platform, site, data, block):
    linux = platform == "linux"
    selector, remove, ring = (8, 215, 0) if linux else (16, 73, 16)
    paired = site.action == "unmap_value"
    both = "T" if paired else "F"
    k = site.width.bit_length() - 1
    cap = (1 << 63) // site.width
    gate = site.gate
    tail = gate + (16 if linux else 12)
    span = len(data)
    status = site.status
    instructions = [f"Cbz 1 {span}"]
    if k:
        instructions.append(f"Ext (AddR 1 0 0 0 1 31 1 {k})")
    instructions.extend(
        [f"Ldrx 0 {site.slot}", f"Movz {selector} {remove}", "Undefined"]
    )
    if linux:
        instructions.extend(["Ext (AddI 1 0 1 31 0 4095)", "Ext (Csel 1 1 1 7 31 0 3)"])
    else:
        instructions.append("Ext (Csel 1 0 0 7 0 31 2)")
    instructions.extend(
        [
            f"Cbz 7 {span - tail}",
            f"Ldrx 6 {status}",
            f"Ext (Cbr 1 1 6 {span - tail - 8})",
            f"Strx 7 {status}",
        ]
    )
    if paired:
        instructions.append(f"Ext (Ldst 3 0 31 31 0 {status + 8})")
    scale = (
        "left; simp"
        if k == 0
        else "right; conjs { simp } { apply code_window >> { arith | assumption } } { apply wadd_small >> arith }"
    )
    program, memory, header = block(name, site, data, ring, instructions)
    return f"""{header}
theorem {name}_checked: {site.test(platform)} {name}
proof
  unfold [{platform}_unmap_def, unmap_block_def]; conjs
  {{ simp [{name}_def, extent_def] }}
  {{ exists "\\x. {memory}"; simp [{name}_def, loaded_def] }}
  {{ arith }} {{ arith }}
  intro
  have code "installed ({program}) (fetch h) p" {{ apply {name}_decoded >> assumption }}
  simp_at code [installed_def, add_assoc]
  have tail "unmap_tail {both} {status} (p + {tail}) (p + {span}) (fetch h)"
  {{ unfold [unmap_tail_def]; {"right" if paired else "left"}; conjs >> {{ arith | assumption | {{ simp [add_assoc] >> assumption }} }} }}
  have slot "r 31 + {status} = (r 31 + {status - 8}) + 8" {{ arith }}
  split
  {{ intro
    apply at_return "base" "length" {{ assumption }}
    apply unmap_prefix "{k}" "{cap}" "p + {gate - 4}" "owns"
    {{ simp [page_stride_def] }} {{ assumption }}
    {{ apply code_window >> {{ arith | assumption }} }}
    {{ arith }} {{ arith }}
    {{ unfold [page_scale_def]; {scale} }}
    {{ apply code_window >> {{ arith | assumption }} }}
    {{ arith }} {{ arith }} {{ assumption }}
    intro
    apply unmap_call "p + {tail}" "{status}"
    {{ simp }} {{ simp }} {{ assumption }} {{ assumption }} {{ assumption }}
    {{ apply unmap_{platform}_answer }} {{ assumption }} {{ arith }} {{ assumption }} {{ assumption }} {{ assumption }}
    intro
    have post "p + {tail} = p + {gate} + {tail - gate}" {{ arith }}
    rewrite [post]; apply {platform}_page_event >> {{ assumption | arith | {{ apply {name}_trap; assumption }} | {{ simp [add_assoc]; assumption }} }} }}
  {{ intro
    apply at_return "base" "length" {{ assumption }}
    apply unmap_direct "{both}" "{status}" "r 31 + {status - 8}"
    {{ apply unmap_tail_kept "{both}" "{status}" "p + {tail}" "p + {span}" "h" >> {{ assumption | arith | {{ intro; simp }} }} }}
    {{ arith }} {{ assumption }} {{ assumption }} }}
qed
"""
