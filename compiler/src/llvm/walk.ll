define internal void @pel.walk.@ROOT@(ptr %top, i64 %start) {
entry:
  br label %walk
walk:
  %cursor = phi ptr [ %top, %entry ], [ %link, %pop ]@CELLS@
  %link = phi ptr [ null, %entry ], [ %up, %pop ]@LINKS@
  %encoded = phi i64 [ %start, %entry ], [ %resume, %pop ]@STATES@
  %state = and i64 %encoded, 9223372036854775807
  switch i64 %state, label %invalid [
@TARGETS@  ]
invalid:
  unreachable
@VISITS@complete:
  %base = phi ptr @BASES@
  %root = icmp eq ptr %link, null
  br i1 %root, label %done, label %pop
pop:
  %saved = load %View, ptr %link, align 8
  %up = extractvalue %View %saved, 0
  %resume = extractvalue %View %saved, 1
  store ptr %base, ptr %link, align 8
  call void @pel.release(ptr %link)
  br label %walk
done:
  ret void
}
