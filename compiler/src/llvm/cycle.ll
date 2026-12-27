define internal ptr @pel.begin.@TYPE@(ptr %base, i64 %count, i64 %n) alwaysinline {
entry:
  %first = getelementptr [@STRIDE@ x i8], ptr %base, i64 %n
  %word = getelementptr i8, ptr %first, i64 @MARK@
  %size = load i64, ptr %word, align 8
  %marked = or i64 %size, -9223372036854775808
  store i64 %marked, ptr %word, align 8
  %last = sub i64 %count, 1
  %cell = getelementptr [@STRIDE@ x i8], ptr %base, i64 %last
  ret ptr %cell
}

define internal void @pel.trim.@TYPE@(ptr %slot, i64 %n) {
entry:
  %before = load %View, ptr %slot, align 8
  %count = extractvalue %View %before, 1
  %more = icmp ugt i64 %count, %n
  br i1 %more, label %visit, label %done
visit:
  %base = extractvalue %View %before, 0
  %cell = call ptr @pel.begin.@TYPE@(ptr %base, i64 %count, i64 %n)
  call void @pel.walk.@ROOT@(ptr %cell, i64 @ENTRY@)
  br label %done
done:
  ret void
}
