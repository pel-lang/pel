define internal void @pel.trim.@TYPE@(ptr %slot, i64 %n) {
entry:
  %before = load %View, ptr %slot, align 8
  %count = extractvalue %View %before, 1
  %base = extractvalue %View %before, 0
  br label %loop
loop:
  %i = phi i64 [ %count, %entry ], [ %next, %release ]
  %more = icmp ugt i64 %i, %n
  br i1 %more, label %release, label %done
release:
  %next = sub i64 %i, 1
  %cell = getelementptr [@STRIDE@ x i8], ptr %base, i64 %next
@FIELDS@  br label %loop
done:
  ret void
}
