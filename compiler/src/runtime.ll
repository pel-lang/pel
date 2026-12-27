%View = type { ptr, i64 }
%Result = type { i64, i64 }

declare i16 @llvm.bswap.i16(i16)
declare i32 @llvm.bswap.i32(i32)
declare i64 @llvm.bswap.i64(i64)
declare void @llvm.trap()
declare void @llvm.assume(i1)
declare {i64, i1} @llvm.uadd.with.overflow.i64(i64, i64)
declare {i64, i1} @llvm.usub.with.overflow.i64(i64, i64)
declare {i64, i1} @llvm.umul.with.overflow.i64(i64, i64)
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare ptr @realloc(ptr, i64) nobuiltin
declare void @free(ptr) nobuiltin
declare i64 @read(i32, ptr, i64)
declare i64 @write(i32, ptr, i64)
declare ptr @errno_address()

define internal void @pel.release(ptr %slot) alwaysinline {
start:
  %p = load ptr, ptr %slot, align 8
  %some = icmp ne ptr %p, null
  br i1 %some, label %dealloc, label %done
dealloc:
  call void @free(ptr %p) nobuiltin
  store %View zeroinitializer, ptr %slot, align 8
  br label %done
done:
  ret void
}

define internal i64 @pel.resize(ptr %slot, i64 %n, i64 %stride) {
start:
  %before = load %View, ptr %slot, align 8
  %status = call i64 @pel.change(ptr %slot, %View %before, i64 %n, i64 %stride)
  ret i64 %status
}

define internal i64 @pel.change(ptr %slot, %View %before, i64 %n, i64 %stride) alwaysinline {
start:
  %limit = udiv i64 9223372036854775807, %stride
  %ok = icmp ule i64 %n, %limit
  br i1 %ok, label %inspect, label %overflow
overflow:
  ret i64 75
inspect:
  %prior = extractvalue %View %before, 1
  %same = icmp eq i64 %prior, %n
  br i1 %same, label %done, label %shape
shape:
  %empty = icmp eq i64 %n, 0
  br i1 %empty, label %release, label %alloc
release:
  call void @pel.release(ptr %slot)
  br label %done
alloc:
  %ptr = extractvalue %View %before, 0
  %bytes = mul i64 %n, %stride
  %base = call ptr @realloc(ptr %ptr, i64 %bytes) nobuiltin
  %oom = icmp eq ptr %base, null
  br i1 %oom, label %fail, label %success
fail:
  ret i64 12
success:
  %grow = icmp ugt i64 %n, %prior
  br i1 %grow, label %init, label %set
init:
  %offset = mul i64 %prior, %stride
  %dst = getelementptr i8, ptr %base, i64 %offset
  %extra = sub i64 %bytes, %offset
  call void @llvm.memset.p0.i64(ptr %dst, i8 0, i64 %extra, i1 false)
  br label %set
set:
  %first = insertvalue %View poison, ptr %base, 0
  %both = insertvalue %View %first, i64 %n, 1
  store %View %both, ptr %slot, align 8
  br label %done
done:
  ret i64 0
}

define internal void @pel.guard(i1 %check) alwaysinline {
entry:
  br i1 %check, label %ok, label %trap
trap:
  call void @llvm.trap()
  unreachable
ok:
  ret void
}
