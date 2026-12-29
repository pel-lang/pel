from author import bookends, capacity, scopes
from verify import Rejected


def demand(platform, layout, image="image"):
    bookends.boundaries(layout)
    if layout.value:
        raise Rejected("the ordinary page call needs a single status result")
    slot = layout.outgoing + 24 + 8 * layout.inputs
    _, leave, _, _ = list(capacity.layers(layout))[-1]
    return (
        f"scalar_page {scopes.target(platform)} {layout.frame} {layout.outgoing} "
        f"{layout.inputs} {slot} {leave} expected {image}"
    )


def contract(inputs):
    equalities = ["expected_def"]
    words = []
    for i in range(inputs):
        words.append(f'      have index{i} "{i} < {inputs}" {{ arith }}')
        words.append(f'      use saved "{i}"')
        words.append(f'      have same{i} "s {i} = r {i}" {{ assumption }}')
        equalities.append(f"same{i}")
    facts = "\n".join(words)
    return f"""unfold [scalar_contract_def]; split
    {{ intro; have small "!i. i < {inputs} ==> r i < WORD" {{ assumption }}
      simp [admitted_def] >> {{ conjs >> {{ apply small; arith }} }} }}
    {{ intro; have saved "!i. i < {inputs} ==> s i = r i /\\ r i < WORD" {{ assumption }}
{facts}
      rewrite [{", ".join(equalities)}]
      ifcases; apply scalar_same; {{ arith | {{ diffs; arith }} | {{ simp [WORD_def]; arith }} }} }}"""


def prove(platform, layout):
    goal = demand(platform, layout, "emitted")
    _, _, resume, _, _ = bookends.boundaries(layout)
    enter, _, _, _ = list(capacity.layers(layout))[-1]
    fence = layout.outgoing + 24 + 8 * (layout.inputs + len(layout.mappings))
    steps = "apply page_inputs_step { arith } { arith }; " * len(layout.mappings)
    return f"""  have body_request "request body" {{ apply exact_image }}
  unfold_at body_request [request_def]
  have invoked "{goal}"
  {{ apply scalar_page_wrap "body" "admitted" "{fence}" "{layout.wrapper}" "{resume}" "{enter}"
    {{ assumption }} {bookends.aligned(layout.wrapper)} {{ arith }} {{ assumption }} {{ arith }}
    {{ {steps}apply page_inputs_first }}
    {{ {contract(layout.inputs)} }}
    {{ assumption }} }}"""
