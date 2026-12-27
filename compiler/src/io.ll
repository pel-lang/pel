
define internal %Result @pel.OP(i64 %fd, %View %data) {
entry:
  %base = extractvalue %View %data, 0
  %n = extractvalue %View %data, 1
  %accept = icmp ule i64 %fd, 2147483647
  br i1 %accept, label %start, label %bad
bad:
  ret %Result { i64 0, i64 9 }
start:
  %f = trunc i64 %fd to i32
  br label %attempt
attempt:
  %k = call i64 @OP(i32 %f, ptr %base, i64 %n)
  %ok = icmp sge i64 %k, 0
  br i1 %ok, label %success, label %failure
failure:
  %addr = call ptr @errno_address()
  %e = load i32, ptr %addr, align 4
  %again = icmp eq i32 %e, 4
  br i1 %again, label %attempt, label %abort
abort:
  %errno = zext i32 %e to i64
  %unset = icmp eq i32 %e, 0
  %status = select i1 %unset, i64 5, i64 %errno
  %res = insertvalue %Result zeroinitializer, i64 %status, 1
  ret %Result %res
success:
  %fits = icmp ule i64 %k, %n
  br i1 %fits, label %return, label %invalid
invalid:
  ret %Result { i64 0, i64 5 }
return:
  %out = insertvalue %Result zeroinitializer, i64 %k, 0
  ret %Result %out
}
