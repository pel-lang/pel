define internal void @pel.release.@TYPE@(ptr %slot)@INLINE@ {
entry:
  call void @pel.trim.@TYPE@(ptr %slot, i64 0)
  call void @pel.release(ptr %slot)
  ret void
}

define internal i64 @pel.resize.@TYPE@(ptr %slot, i64 %n, i64 %stride) {
entry:
  %before = load %View, ptr %slot, align 8
  %count = extractvalue %View %before, 1
  %less = icmp ult i64 %n, %count
  br i1 %less, label %trim, label %grow
trim:
  call void @pel.trim.@TYPE@(ptr %slot, i64 %n)
  %empty = icmp eq i64 %n, 0
  br i1 %empty, label %release, label %publish
release:
  call void @pel.release(ptr %slot)
  ret i64 0
publish:
  %after = insertvalue %View %before, i64 %n, 1
  store %View %after, ptr %slot, align 8
  ret i64 0
grow:
  %status = call i64 @pel.resize(ptr %slot, i64 %n, i64 %stride)
  ret i64 %status
}
