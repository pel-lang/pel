bench_floor:
0000  d65f03c0  ret

batch_join8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0203f3  mov       x19, x2
0010  cb020028  sub       x8, x1, x2
0014  eb08009f  cmp       x4, x8
0018  54000128  b.hi      +0x3c
001c  b40000e4  cbz       x4, +0x38
0020  8b130000  add       x0, x0, x19
0024  aa0303e1  mov       x1, x3
0028  aa0403e2  mov       x2, x4
002c  aa0403f4  mov       x20, x4
0030  94000062  bl        memcpy.stub
0034  aa1403e4  mov       x4, x20
0038  8b130093  add       x19, x4, x19
003c  aa1303e0  mov       x0, x19
0040  a9417bfd  ldp       x29, x30, [sp, #0x10]
0044  a8c24ff4  ldp       x20, x19, [sp], #0x20
0048  d65f03c0  ret

batch_join64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0203f3  mov       x19, x2
0010  cb020028  sub       x8, x1, x2
0014  eb08009f  cmp       x4, x8
0018  54000128  b.hi      +0x3c
001c  b40000e4  cbz       x4, +0x38
0020  d37df082  lsl       x2, x4, #3
0024  8b130c00  add       x0, x0, x19, lsl #3
0028  aa0303e1  mov       x1, x3
002c  aa0403f4  mov       x20, x4
0030  94000075  bl        memcpy.stub
0034  aa1403e4  mov       x4, x20
0038  8b130093  add       x19, x4, x19
003c  aa1303e0  mov       x0, x19
0040  a9417bfd  ldp       x29, x30, [sp, #0x10]
0044  a8c24ff4  ldp       x20, x19, [sp], #0x20
0048  d65f03c0  ret

batch_push_all8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0203f3  mov       x19, x2
0010  cb020028  sub       x8, x1, x2
0014  eb08009f  cmp       x4, x8
0018  54000128  b.hi      +0x3c
001c  b40000e4  cbz       x4, +0x38
0020  8b130000  add       x0, x0, x19
0024  aa0303e1  mov       x1, x3
0028  aa0403e2  mov       x2, x4
002c  aa0403f4  mov       x20, x4
0030  94000062  bl        memcpy.stub
0034  aa1403e4  mov       x4, x20
0038  8b130093  add       x19, x4, x19
003c  aa1303e0  mov       x0, x19
0040  a9417bfd  ldp       x29, x30, [sp, #0x10]
0044  a8c24ff4  ldp       x20, x19, [sp], #0x20
0048  d65f03c0  ret

batch_push_all64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0203f3  mov       x19, x2
0010  cb020028  sub       x8, x1, x2
0014  eb08009f  cmp       x4, x8
0018  54000128  b.hi      +0x3c
001c  b40000e4  cbz       x4, +0x38
0020  d37df082  lsl       x2, x4, #3
0024  8b130c00  add       x0, x0, x19, lsl #3
0028  aa0303e1  mov       x1, x3
002c  aa0403f4  mov       x20, x4
0030  94000075  bl        memcpy.stub
0034  aa1403e4  mov       x4, x20
0038  8b130093  add       x19, x4, x19
003c  aa1303e0  mov       x0, x19
0040  a9417bfd  ldp       x29, x30, [sp, #0x10]
0044  a8c24ff4  ldp       x20, x19, [sp], #0x20
0048  d65f03c0  ret

batch_gather8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0203f3  mov       x19, x2
0010  cb050088  sub       x8, x4, x5
0014  cb020029  sub       x9, x1, x2
0018  eb0900df  cmp       x6, x9
001c  fa459080  ccmp      x4, x5, #0x0, ls
0020  fa4820c2  ccmp      x6, x8, #0x2, hs
0024  54000128  b.hi      +0x48
0028  b40000e6  cbz       x6, +0x44
002c  8b130000  add       x0, x0, x19
0030  8b050061  add       x1, x3, x5
0034  aa0603e2  mov       x2, x6
0038  aa0603f4  mov       x20, x6
003c  940000ae  bl        memcpy.stub
0040  aa1403e6  mov       x6, x20
0044  8b1300d3  add       x19, x6, x19
0048  aa1303e0  mov       x0, x19
004c  a9417bfd  ldp       x29, x30, [sp, #0x10]
0050  a8c24ff4  ldp       x20, x19, [sp], #0x20
0054  d65f03c0  ret

batch_gather64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0203f3  mov       x19, x2
0010  cb050088  sub       x8, x4, x5
0014  cb020029  sub       x9, x1, x2
0018  eb0900df  cmp       x6, x9
001c  fa459080  ccmp      x4, x5, #0x0, ls
0020  fa4820c2  ccmp      x6, x8, #0x2, hs
0024  54000128  b.hi      +0x48
0028  b40000e6  cbz       x6, +0x44
002c  8b050c61  add       x1, x3, x5, lsl #3
0030  d37df0c2  lsl       x2, x6, #3
0034  8b130c00  add       x0, x0, x19, lsl #3
0038  aa0603f4  mov       x20, x6
003c  940000c4  bl        memcpy.stub
0040  aa1403e6  mov       x6, x20
0044  8b1300d3  add       x19, x6, x19
0048  aa1303e0  mov       x0, x19
004c  a9417bfd  ldp       x29, x30, [sp, #0x10]
0050  a8c24ff4  ldp       x20, x19, [sp], #0x20
0054  d65f03c0  ret

batch_window8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0203f3  mov       x19, x2
0010  cb050088  sub       x8, x4, x5
0014  cb020029  sub       x9, x1, x2
0018  eb0900df  cmp       x6, x9
001c  fa459080  ccmp      x4, x5, #0x0, ls
0020  fa4820c2  ccmp      x6, x8, #0x2, hs
0024  54000128  b.hi      +0x48
0028  b40000e6  cbz       x6, +0x44
002c  8b130000  add       x0, x0, x19
0030  8b050061  add       x1, x3, x5
0034  aa0603e2  mov       x2, x6
0038  aa0603f4  mov       x20, x6
003c  940000ae  bl        memcpy.stub
0040  aa1403e6  mov       x6, x20
0044  8b1300d3  add       x19, x6, x19
0048  aa1303e0  mov       x0, x19
004c  a9417bfd  ldp       x29, x30, [sp, #0x10]
0050  a8c24ff4  ldp       x20, x19, [sp], #0x20
0054  d65f03c0  ret

batch_window64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0203f3  mov       x19, x2
0010  cb050088  sub       x8, x4, x5
0014  cb020029  sub       x9, x1, x2
0018  eb0900df  cmp       x6, x9
001c  fa459080  ccmp      x4, x5, #0x0, ls
0020  fa4820c2  ccmp      x6, x8, #0x2, hs
0024  54000128  b.hi      +0x48
0028  b40000e6  cbz       x6, +0x44
002c  8b050c61  add       x1, x3, x5, lsl #3
0030  d37df0c2  lsl       x2, x6, #3
0034  8b130c00  add       x0, x0, x19, lsl #3
0038  aa0603f4  mov       x20, x6
003c  940000c4  bl        memcpy.stub
0040  aa1403e6  mov       x6, x20
0044  8b1300d3  add       x19, x6, x19
0048  aa1303e0  mov       x0, x19
004c  a9417bfd  ldp       x29, x30, [sp, #0x10]
0050  a8c24ff4  ldp       x20, x19, [sp], #0x20
0054  d65f03c0  ret

batch_grow_batch8:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0203f3  mov       x19, x2
0010  cb020028  sub       x8, x1, x2
0014  eb08009f  cmp       x4, x8
0018  54000128  b.hi      +0x3c
001c  b40000e4  cbz       x4, +0x38
0020  8b130000  add       x0, x0, x19
0024  aa0303e1  mov       x1, x3
0028  aa0403e2  mov       x2, x4
002c  aa0403f4  mov       x20, x4
0030  94000088  bl        memcpy.stub
0034  aa1403e4  mov       x4, x20
0038  8b130093  add       x19, x4, x19
003c  aa1303e0  mov       x0, x19
0040  a9417bfd  ldp       x29, x30, [sp, #0x10]
0044  a8c24ff4  ldp       x20, x19, [sp], #0x20
0048  d65f03c0  ret

batch_grow_batch64:
0000  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0004  a9017bfd  stp       x29, x30, [sp, #0x10]
0008  910043fd  add       x29, sp, #0x10
000c  aa0203f3  mov       x19, x2
0010  cb020028  sub       x8, x1, x2
0014  eb08009f  cmp       x4, x8
0018  54000128  b.hi      +0x3c
001c  b40000e4  cbz       x4, +0x38
0020  d37df082  lsl       x2, x4, #3
0024  8b130c00  add       x0, x0, x19, lsl #3
0028  aa0303e1  mov       x1, x3
002c  aa0403f4  mov       x20, x4
0030  9400009b  bl        memcpy.stub
0034  aa1403e4  mov       x4, x20
0038  8b130093  add       x19, x4, x19
003c  aa1303e0  mov       x0, x19
0040  a9417bfd  ldp       x29, x30, [sp, #0x10]
0044  a8c24ff4  ldp       x20, x19, [sp], #0x20
0048  d65f03c0  ret

batch_replace_tail8:
0000  cb050028  sub       x8, x1, x5
0004  eb08009f  cmp       x4, x8
0008  54000208  b.hi      +0x48
000c  b40001c4  cbz       x4, +0x44
0010  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0014  a9017bfd  stp       x29, x30, [sp, #0x10]
0018  910043fd  add       x29, sp, #0x10
001c  8b050000  add       x0, x0, x5
0020  aa0303e1  mov       x1, x3
0024  aa0403e2  mov       x2, x4
0028  aa0503f3  mov       x19, x5
002c  aa0403f4  mov       x20, x4
0030  9400003b  bl        memcpy.stub
0034  aa1403e4  mov       x4, x20
0038  aa1303e5  mov       x5, x19
003c  a9417bfd  ldp       x29, x30, [sp, #0x10]
0040  a8c24ff4  ldp       x20, x19, [sp], #0x20
0044  8b0400a2  add       x2, x5, x4
0048  aa0203e0  mov       x0, x2
004c  d65f03c0  ret

batch_replace_tail64:
0000  cb050028  sub       x8, x1, x5
0004  eb08009f  cmp       x4, x8
0008  54000208  b.hi      +0x48
000c  b40001c4  cbz       x4, +0x44
0010  a9be4ff4  stp       x20, x19, [sp, #-0x20]!
0014  a9017bfd  stp       x29, x30, [sp, #0x10]
0018  910043fd  add       x29, sp, #0x10
001c  d37df082  lsl       x2, x4, #3
0020  8b050c00  add       x0, x0, x5, lsl #3
0024  aa0303e1  mov       x1, x3
0028  aa0503f3  mov       x19, x5
002c  aa0403f4  mov       x20, x4
0030  9400004f  bl        memcpy.stub
0034  aa1403e4  mov       x4, x20
0038  aa1303e5  mov       x5, x19
003c  a9417bfd  ldp       x29, x30, [sp, #0x10]
0040  a8c24ff4  ldp       x20, x19, [sp], #0x20
0044  8b0400a2  add       x2, x5, x4
0048  aa0203e0  mov       x0, x2
004c  d65f03c0  ret
