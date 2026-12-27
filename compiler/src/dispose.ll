define internal void @pel.dispose@TYPE@(ptr %start, i64 %count) noinline {
entry:
  br label %step
step:
  %n = phi i64 [ %count, %entry ], [ %index, %step ]
  %index = sub i64 %n, 1
  %slot = getelementptr %View, ptr %start, i64 %index
  call void @pel.release@TYPE@(ptr %slot)
  %more = icmp ne i64 %index, 0
  br i1 %more, label %step, label %done
done:
  ret void
}
