#!/bin/sh
set -e
cd "$(dirname "$0")/.."
cargo build -q --release -p pel-prover -p pel
mkdir -p build
sh hol/modules.sh > build/modules.log 2>&1 &
modules=$!
guard="python3 -I hol/guard.py"
t=prover/theories
model="$t/bool.thy $t/num.thy $t/tree.thy $t/arith.thy $t/pel.thy $t/borrow.thy
  $t/arm.thy $t/machine.thy $t/decoding.thy"
$guard ./target/release/pel-prover $model $t/example.thy $t/functions.thy $t/add_loop.thy \
  $t/neon.thy $t/fast.thy \
  --export build/pel.holproof \
  suc_not_zero suc_inj num_induct add_def lt_def le_def mult_def BIT0_def \
  BIT1_def DIV_def MOD_def WORD_def cond_true cond_false aexp_Lit_Var \
  aexp_Lit_Len aexp_Lit_Plus aexp_Lit_Shr8 aexp_Lit_Read aexp_Lit_Times \
  aexp_Var_Len aexp_Var_Plus aexp_Var_Shr8 aexp_Var_Read aexp_Var_Times \
  aexp_Len_Plus aexp_Len_Shr8 aexp_Len_Read aexp_Len_Times aexp_Plus_Shr8 \
  aexp_Plus_Read aexp_Plus_Times aexp_Shr8_Read aexp_Shr8_Times \
  aexp_Read_Times aexp_Lit_inj aexp_Var_inj aexp_Len_inj aexp_Plus_inj \
  aexp_Shr8_inj aexp_Read_inj aexp_Times_inj aexp_induct bexp_Less_Equal \
  bexp_Less_Not bexp_Less_And bexp_Equal_Not bexp_Equal_And bexp_Not_And \
  bexp_Less_inj bexp_Equal_inj bexp_Not_inj bexp_And_inj bexp_induct \
  com_Skip_Assign com_Skip_Write com_Skip_Seq com_Skip_If com_Skip_While \
  com_Skip_BorrowMut com_Skip_BorrowShared com_Assign_Write com_Assign_Seq \
  com_Assign_If com_Assign_While com_Assign_BorrowMut com_Assign_BorrowShared \
  com_Write_Seq com_Write_If com_Write_While com_Write_BorrowMut \
  com_Write_BorrowShared com_Seq_If com_Seq_While com_Seq_BorrowMut \
  com_Seq_BorrowShared com_If_While com_If_BorrowMut com_If_BorrowShared \
  com_While_BorrowMut com_While_BorrowShared com_BorrowMut_BorrowShared \
  com_Assign_inj com_Write_inj com_Seq_inj com_If_inj com_While_inj \
  com_BorrowMut_inj com_BorrowShared_inj com_induct perm_Dead_Locked \
  perm_Dead_Shared perm_Dead_Unique perm_Locked_Shared perm_Locked_Unique \
  perm_Shared_Unique perm_induct vinstr_Vldr_Vceq vinstr_Vldr_Vmin \
  vinstr_Vldr_Vminv vinstr_Vldr_Vmov vinstr_Vceq_Vmin vinstr_Vceq_Vminv \
  vinstr_Vceq_Vmov vinstr_Vmin_Vminv vinstr_Vmin_Vmov vinstr_Vminv_Vmov \
  vinstr_Vldr_inj vinstr_Vceq_inj vinstr_Vmin_inj vinstr_Vminv_inj \
  vinstr_Vmov_inj vinstr_induct instr_Movz_Mov instr_Movz_Add instr_Movz_Lsr8 \
  instr_Movz_Cmp instr_Movz_CsetEq instr_Movz_CsetLo instr_Movz_Ldrb \
  instr_Movz_Strb instr_Movz_Cbz instr_Movz_Branch instr_Movz_Ret \
  instr_Movz_Undefined instr_Movz_Addi instr_Movz_Subi instr_Movz_Bne \
  instr_Movz_Blo instr_Movz_Vector instr_Movz_Mul instr_Movz_Subsp \
  instr_Movz_Addsp instr_Movz_Strx instr_Movz_Ldrx instr_Movz_Adr \
  instr_Movz_Blr instr_Mov_Add instr_Mov_Lsr8 instr_Mov_Cmp instr_Mov_CsetEq \
  instr_Mov_CsetLo instr_Mov_Ldrb instr_Mov_Strb instr_Mov_Cbz \
  instr_Mov_Branch instr_Mov_Ret instr_Mov_Undefined instr_Mov_Addi \
  instr_Mov_Subi instr_Mov_Bne instr_Mov_Blo instr_Mov_Vector instr_Mov_Mul \
  instr_Mov_Subsp instr_Mov_Addsp instr_Mov_Strx instr_Mov_Ldrx instr_Mov_Adr \
  instr_Mov_Blr instr_Add_Lsr8 instr_Add_Cmp instr_Add_CsetEq instr_Add_CsetLo \
  instr_Add_Ldrb instr_Add_Strb instr_Add_Cbz instr_Add_Branch instr_Add_Ret \
  instr_Add_Undefined instr_Add_Addi instr_Add_Subi instr_Add_Bne \
  instr_Add_Blo instr_Add_Vector instr_Add_Mul instr_Add_Subsp instr_Add_Addsp \
  instr_Add_Strx instr_Add_Ldrx instr_Add_Adr instr_Add_Blr instr_Lsr8_Cmp \
  instr_Lsr8_CsetEq instr_Lsr8_CsetLo instr_Lsr8_Ldrb instr_Lsr8_Strb \
  instr_Lsr8_Cbz instr_Lsr8_Branch instr_Lsr8_Ret instr_Lsr8_Undefined \
  instr_Lsr8_Addi instr_Lsr8_Subi instr_Lsr8_Bne instr_Lsr8_Blo \
  instr_Lsr8_Vector instr_Lsr8_Mul instr_Lsr8_Subsp instr_Lsr8_Addsp \
  instr_Lsr8_Strx instr_Lsr8_Ldrx instr_Lsr8_Adr instr_Lsr8_Blr \
  instr_Cmp_CsetEq instr_Cmp_CsetLo instr_Cmp_Ldrb instr_Cmp_Strb \
  instr_Cmp_Cbz instr_Cmp_Branch instr_Cmp_Ret instr_Cmp_Undefined \
  instr_Cmp_Addi instr_Cmp_Subi instr_Cmp_Bne instr_Cmp_Blo instr_Cmp_Vector \
  instr_Cmp_Mul instr_Cmp_Subsp instr_Cmp_Addsp instr_Cmp_Strx instr_Cmp_Ldrx \
  instr_Cmp_Adr instr_Cmp_Blr instr_CsetEq_CsetLo instr_CsetEq_Ldrb \
  instr_CsetEq_Strb instr_CsetEq_Cbz instr_CsetEq_Branch instr_CsetEq_Ret \
  instr_CsetEq_Undefined instr_CsetEq_Addi instr_CsetEq_Subi instr_CsetEq_Bne \
  instr_CsetEq_Blo instr_CsetEq_Vector instr_CsetEq_Mul instr_CsetEq_Subsp \
  instr_CsetEq_Addsp instr_CsetEq_Strx instr_CsetEq_Ldrx instr_CsetEq_Adr \
  instr_CsetEq_Blr instr_CsetLo_Ldrb instr_CsetLo_Strb instr_CsetLo_Cbz \
  instr_CsetLo_Branch instr_CsetLo_Ret instr_CsetLo_Undefined \
  instr_CsetLo_Addi instr_CsetLo_Subi instr_CsetLo_Bne instr_CsetLo_Blo \
  instr_CsetLo_Vector instr_CsetLo_Mul instr_CsetLo_Subsp instr_CsetLo_Addsp \
  instr_CsetLo_Strx instr_CsetLo_Ldrx instr_CsetLo_Adr instr_CsetLo_Blr \
  instr_Ldrb_Strb instr_Ldrb_Cbz instr_Ldrb_Branch instr_Ldrb_Ret \
  instr_Ldrb_Undefined instr_Ldrb_Addi instr_Ldrb_Subi instr_Ldrb_Bne \
  instr_Ldrb_Blo instr_Ldrb_Vector instr_Ldrb_Mul instr_Ldrb_Subsp \
  instr_Ldrb_Addsp instr_Ldrb_Strx instr_Ldrb_Ldrx instr_Ldrb_Adr \
  instr_Ldrb_Blr instr_Strb_Cbz instr_Strb_Branch instr_Strb_Ret \
  instr_Strb_Undefined instr_Strb_Addi instr_Strb_Subi instr_Strb_Bne \
  instr_Strb_Blo instr_Strb_Vector instr_Strb_Mul instr_Strb_Subsp \
  instr_Strb_Addsp instr_Strb_Strx instr_Strb_Ldrx instr_Strb_Adr \
  instr_Strb_Blr instr_Cbz_Branch instr_Cbz_Ret instr_Cbz_Undefined \
  instr_Cbz_Addi instr_Cbz_Subi instr_Cbz_Bne instr_Cbz_Blo instr_Cbz_Vector \
  instr_Cbz_Mul instr_Cbz_Subsp instr_Cbz_Addsp instr_Cbz_Strx instr_Cbz_Ldrx \
  instr_Cbz_Adr instr_Cbz_Blr instr_Branch_Ret instr_Branch_Undefined \
  instr_Branch_Addi instr_Branch_Subi instr_Branch_Bne instr_Branch_Blo \
  instr_Branch_Vector instr_Branch_Mul instr_Branch_Subsp instr_Branch_Addsp \
  instr_Branch_Strx instr_Branch_Ldrx instr_Branch_Adr instr_Branch_Blr \
  instr_Ret_Undefined instr_Ret_Addi instr_Ret_Subi instr_Ret_Bne \
  instr_Ret_Blo instr_Ret_Vector instr_Ret_Mul instr_Ret_Subsp instr_Ret_Addsp \
  instr_Ret_Strx instr_Ret_Ldrx instr_Ret_Adr instr_Ret_Blr \
  instr_Undefined_Addi instr_Undefined_Subi instr_Undefined_Bne \
  instr_Undefined_Blo instr_Undefined_Vector instr_Undefined_Mul \
  instr_Undefined_Subsp instr_Undefined_Addsp instr_Undefined_Strx \
  instr_Undefined_Ldrx instr_Undefined_Adr instr_Undefined_Blr instr_Addi_Subi \
  instr_Addi_Bne instr_Addi_Blo instr_Addi_Vector instr_Addi_Mul \
  instr_Addi_Subsp instr_Addi_Addsp instr_Addi_Strx instr_Addi_Ldrx \
  instr_Addi_Adr instr_Addi_Blr instr_Subi_Bne instr_Subi_Blo \
  instr_Subi_Vector instr_Subi_Mul instr_Subi_Subsp instr_Subi_Addsp \
  instr_Subi_Strx instr_Subi_Ldrx instr_Subi_Adr instr_Subi_Blr instr_Bne_Blo \
  instr_Bne_Vector instr_Bne_Mul instr_Bne_Subsp instr_Bne_Addsp \
  instr_Bne_Strx instr_Bne_Ldrx instr_Bne_Adr instr_Bne_Blr instr_Blo_Vector \
  instr_Blo_Mul instr_Blo_Subsp instr_Blo_Addsp instr_Blo_Strx instr_Blo_Ldrx \
  instr_Blo_Adr instr_Blo_Blr instr_Vector_Mul instr_Vector_Subsp \
  instr_Vector_Addsp instr_Vector_Strx instr_Vector_Ldrx instr_Vector_Adr \
  instr_Vector_Blr instr_Mul_Subsp instr_Mul_Addsp instr_Mul_Strx \
  instr_Mul_Ldrx instr_Mul_Adr instr_Mul_Blr instr_Subsp_Addsp \
  instr_Subsp_Strx instr_Subsp_Ldrx instr_Subsp_Adr instr_Subsp_Blr \
  instr_Addsp_Strx instr_Addsp_Ldrx instr_Addsp_Adr instr_Addsp_Blr \
  instr_Strx_Ldrx instr_Strx_Adr instr_Strx_Blr instr_Ldrx_Adr instr_Ldrx_Blr \
  instr_Adr_Blr instr_Movz_inj instr_Mov_inj instr_Add_inj instr_Lsr8_inj \
  instr_Cmp_inj instr_CsetEq_inj instr_CsetLo_inj instr_Ldrb_inj \
  instr_Strb_inj instr_Cbz_inj instr_Branch_inj instr_Addi_inj instr_Subi_inj \
  instr_Bne_inj instr_Blo_inj instr_Vector_inj instr_Mul_inj instr_Subsp_inj \
  instr_Addsp_inj instr_Strx_inj instr_Ldrx_inj instr_Adr_inj instr_Blr_inj \
  instr_induct mach_Mach_inj mach_induct bytes_End_Byte bytes_Byte_inj \
  bytes_induct code_Nil_Cons code_Cons_inj code_induct UPDATE_def DIFF_def \
  splice_def slice_def aval_def bval_def asafe_def bsafe_def fits_def \
  exec_rule1 exec_rule2 exec_rule3 exec_rule4 exec_rule5 exec_rule6 exec_rule7 \
  exec_rule8 exec_rule9 exec_rule10 exec_induct wp_def vc_def verified_def \
  total_def deterministic soundness readable_def lend_def share_def acheck_def \
  bcheck_def ccheck_def view_def amem_def bmem_def mexec_rule1 mexec_rule2 \
  mexec_rule3 mexec_rule4 mexec_rule5 mexec_rule6 mexec_rule7 mexec_rule8 \
  mexec_rule9 mexec_rule10 mexec_induct matches_def apart_def allowed_def \
  owned_def kept_def borrow_sound WADD_def WSUB_def WMUL_def MIN_def MINV_def \
  lanes_def setv_def vgo_def store_def load_def go_def reg_def sext_def \
  decode_def word_def aligned_def fetch_def loaded_def dstep_def runs_rule1 \
  runs_rule2 runs_induct untouched_def saved_def lens_def BACK_def app_def \
  size_def installed_def acomp_def bcomp_def ccomp_def scalar_def layout_def \
  afits_def bfits_def cfits_def func_def func_correct same_perms_def \
  put_perms_def write_to_shared_rejected use_while_lent_rejected \
  use_after_return_rejected add_loop_def add_loop_verified add_machine_def \
  add_machine_code same_bytes_def equal_slices_def same_bytes_verified \
  same_machine_def same_machine_code abi_def fast_machine_def \
  fast_machine_code put_u32_def be32_def put_u32_verified put_machine_def \
  put_machine_code
$guard python3 -I hol/check.py build/pel.holproof add_machine build/add.bin \
  same_machine build/same.bin put_machine build/put.bin fast_machine build/fast.bin
for name in add same put fast; do
  ./target/release/pel-cpu run $name build/$name.bin
done
./target/release/pel lower examples/bytes.pel build/same.thy same
./target/release/pel lower examples/prefix.pel build/prefix.thy common_prefix starts_at
./target/release/pel lower examples/wire.pel build/wire.thy get_u32 put_u32 round_trip
$guard ./target/release/pel-prover $model $t/link.thy build/same.thy build/prefix.thy build/wire.thy \
  --export build/lowered.holproof \
  suc_not_zero suc_inj num_induct add_def lt_def le_def mult_def BIT0_def \
  BIT1_def DIV_def MOD_def WORD_def cond_true cond_false aexp_Lit_Var \
  aexp_Lit_Len aexp_Lit_Plus aexp_Lit_Shr8 aexp_Lit_Read aexp_Lit_Times \
  aexp_Var_Len aexp_Var_Plus aexp_Var_Shr8 aexp_Var_Read aexp_Var_Times \
  aexp_Len_Plus aexp_Len_Shr8 aexp_Len_Read aexp_Len_Times aexp_Plus_Shr8 \
  aexp_Plus_Read aexp_Plus_Times aexp_Shr8_Read aexp_Shr8_Times \
  aexp_Read_Times aexp_Lit_inj aexp_Var_inj aexp_Len_inj aexp_Plus_inj \
  aexp_Shr8_inj aexp_Read_inj aexp_Times_inj aexp_induct bexp_Less_Equal \
  bexp_Less_Not bexp_Less_And bexp_Equal_Not bexp_Equal_And bexp_Not_And \
  bexp_Less_inj bexp_Equal_inj bexp_Not_inj bexp_And_inj bexp_induct \
  com_Skip_Assign com_Skip_Write com_Skip_Seq com_Skip_If com_Skip_While \
  com_Skip_BorrowMut com_Skip_BorrowShared com_Assign_Write com_Assign_Seq \
  com_Assign_If com_Assign_While com_Assign_BorrowMut com_Assign_BorrowShared \
  com_Write_Seq com_Write_If com_Write_While com_Write_BorrowMut \
  com_Write_BorrowShared com_Seq_If com_Seq_While com_Seq_BorrowMut \
  com_Seq_BorrowShared com_If_While com_If_BorrowMut com_If_BorrowShared \
  com_While_BorrowMut com_While_BorrowShared com_BorrowMut_BorrowShared \
  com_Assign_inj com_Write_inj com_Seq_inj com_If_inj com_While_inj \
  com_BorrowMut_inj com_BorrowShared_inj com_induct perm_Dead_Locked \
  perm_Dead_Shared perm_Dead_Unique perm_Locked_Shared perm_Locked_Unique \
  perm_Shared_Unique perm_induct vinstr_Vldr_Vceq vinstr_Vldr_Vmin \
  vinstr_Vldr_Vminv vinstr_Vldr_Vmov vinstr_Vceq_Vmin vinstr_Vceq_Vminv \
  vinstr_Vceq_Vmov vinstr_Vmin_Vminv vinstr_Vmin_Vmov vinstr_Vminv_Vmov \
  vinstr_Vldr_inj vinstr_Vceq_inj vinstr_Vmin_inj vinstr_Vminv_inj \
  vinstr_Vmov_inj vinstr_induct instr_Movz_Mov instr_Movz_Add instr_Movz_Lsr8 \
  instr_Movz_Cmp instr_Movz_CsetEq instr_Movz_CsetLo instr_Movz_Ldrb \
  instr_Movz_Strb instr_Movz_Cbz instr_Movz_Branch instr_Movz_Ret \
  instr_Movz_Undefined instr_Movz_Addi instr_Movz_Subi instr_Movz_Bne \
  instr_Movz_Blo instr_Movz_Vector instr_Movz_Mul instr_Movz_Subsp \
  instr_Movz_Addsp instr_Movz_Strx instr_Movz_Ldrx instr_Movz_Adr \
  instr_Movz_Blr instr_Mov_Add instr_Mov_Lsr8 instr_Mov_Cmp instr_Mov_CsetEq \
  instr_Mov_CsetLo instr_Mov_Ldrb instr_Mov_Strb instr_Mov_Cbz \
  instr_Mov_Branch instr_Mov_Ret instr_Mov_Undefined instr_Mov_Addi \
  instr_Mov_Subi instr_Mov_Bne instr_Mov_Blo instr_Mov_Vector instr_Mov_Mul \
  instr_Mov_Subsp instr_Mov_Addsp instr_Mov_Strx instr_Mov_Ldrx instr_Mov_Adr \
  instr_Mov_Blr instr_Add_Lsr8 instr_Add_Cmp instr_Add_CsetEq instr_Add_CsetLo \
  instr_Add_Ldrb instr_Add_Strb instr_Add_Cbz instr_Add_Branch instr_Add_Ret \
  instr_Add_Undefined instr_Add_Addi instr_Add_Subi instr_Add_Bne \
  instr_Add_Blo instr_Add_Vector instr_Add_Mul instr_Add_Subsp instr_Add_Addsp \
  instr_Add_Strx instr_Add_Ldrx instr_Add_Adr instr_Add_Blr instr_Lsr8_Cmp \
  instr_Lsr8_CsetEq instr_Lsr8_CsetLo instr_Lsr8_Ldrb instr_Lsr8_Strb \
  instr_Lsr8_Cbz instr_Lsr8_Branch instr_Lsr8_Ret instr_Lsr8_Undefined \
  instr_Lsr8_Addi instr_Lsr8_Subi instr_Lsr8_Bne instr_Lsr8_Blo \
  instr_Lsr8_Vector instr_Lsr8_Mul instr_Lsr8_Subsp instr_Lsr8_Addsp \
  instr_Lsr8_Strx instr_Lsr8_Ldrx instr_Lsr8_Adr instr_Lsr8_Blr \
  instr_Cmp_CsetEq instr_Cmp_CsetLo instr_Cmp_Ldrb instr_Cmp_Strb \
  instr_Cmp_Cbz instr_Cmp_Branch instr_Cmp_Ret instr_Cmp_Undefined \
  instr_Cmp_Addi instr_Cmp_Subi instr_Cmp_Bne instr_Cmp_Blo instr_Cmp_Vector \
  instr_Cmp_Mul instr_Cmp_Subsp instr_Cmp_Addsp instr_Cmp_Strx instr_Cmp_Ldrx \
  instr_Cmp_Adr instr_Cmp_Blr instr_CsetEq_CsetLo instr_CsetEq_Ldrb \
  instr_CsetEq_Strb instr_CsetEq_Cbz instr_CsetEq_Branch instr_CsetEq_Ret \
  instr_CsetEq_Undefined instr_CsetEq_Addi instr_CsetEq_Subi instr_CsetEq_Bne \
  instr_CsetEq_Blo instr_CsetEq_Vector instr_CsetEq_Mul instr_CsetEq_Subsp \
  instr_CsetEq_Addsp instr_CsetEq_Strx instr_CsetEq_Ldrx instr_CsetEq_Adr \
  instr_CsetEq_Blr instr_CsetLo_Ldrb instr_CsetLo_Strb instr_CsetLo_Cbz \
  instr_CsetLo_Branch instr_CsetLo_Ret instr_CsetLo_Undefined \
  instr_CsetLo_Addi instr_CsetLo_Subi instr_CsetLo_Bne instr_CsetLo_Blo \
  instr_CsetLo_Vector instr_CsetLo_Mul instr_CsetLo_Subsp instr_CsetLo_Addsp \
  instr_CsetLo_Strx instr_CsetLo_Ldrx instr_CsetLo_Adr instr_CsetLo_Blr \
  instr_Ldrb_Strb instr_Ldrb_Cbz instr_Ldrb_Branch instr_Ldrb_Ret \
  instr_Ldrb_Undefined instr_Ldrb_Addi instr_Ldrb_Subi instr_Ldrb_Bne \
  instr_Ldrb_Blo instr_Ldrb_Vector instr_Ldrb_Mul instr_Ldrb_Subsp \
  instr_Ldrb_Addsp instr_Ldrb_Strx instr_Ldrb_Ldrx instr_Ldrb_Adr \
  instr_Ldrb_Blr instr_Strb_Cbz instr_Strb_Branch instr_Strb_Ret \
  instr_Strb_Undefined instr_Strb_Addi instr_Strb_Subi instr_Strb_Bne \
  instr_Strb_Blo instr_Strb_Vector instr_Strb_Mul instr_Strb_Subsp \
  instr_Strb_Addsp instr_Strb_Strx instr_Strb_Ldrx instr_Strb_Adr \
  instr_Strb_Blr instr_Cbz_Branch instr_Cbz_Ret instr_Cbz_Undefined \
  instr_Cbz_Addi instr_Cbz_Subi instr_Cbz_Bne instr_Cbz_Blo instr_Cbz_Vector \
  instr_Cbz_Mul instr_Cbz_Subsp instr_Cbz_Addsp instr_Cbz_Strx instr_Cbz_Ldrx \
  instr_Cbz_Adr instr_Cbz_Blr instr_Branch_Ret instr_Branch_Undefined \
  instr_Branch_Addi instr_Branch_Subi instr_Branch_Bne instr_Branch_Blo \
  instr_Branch_Vector instr_Branch_Mul instr_Branch_Subsp instr_Branch_Addsp \
  instr_Branch_Strx instr_Branch_Ldrx instr_Branch_Adr instr_Branch_Blr \
  instr_Ret_Undefined instr_Ret_Addi instr_Ret_Subi instr_Ret_Bne \
  instr_Ret_Blo instr_Ret_Vector instr_Ret_Mul instr_Ret_Subsp instr_Ret_Addsp \
  instr_Ret_Strx instr_Ret_Ldrx instr_Ret_Adr instr_Ret_Blr \
  instr_Undefined_Addi instr_Undefined_Subi instr_Undefined_Bne \
  instr_Undefined_Blo instr_Undefined_Vector instr_Undefined_Mul \
  instr_Undefined_Subsp instr_Undefined_Addsp instr_Undefined_Strx \
  instr_Undefined_Ldrx instr_Undefined_Adr instr_Undefined_Blr instr_Addi_Subi \
  instr_Addi_Bne instr_Addi_Blo instr_Addi_Vector instr_Addi_Mul \
  instr_Addi_Subsp instr_Addi_Addsp instr_Addi_Strx instr_Addi_Ldrx \
  instr_Addi_Adr instr_Addi_Blr instr_Subi_Bne instr_Subi_Blo \
  instr_Subi_Vector instr_Subi_Mul instr_Subi_Subsp instr_Subi_Addsp \
  instr_Subi_Strx instr_Subi_Ldrx instr_Subi_Adr instr_Subi_Blr instr_Bne_Blo \
  instr_Bne_Vector instr_Bne_Mul instr_Bne_Subsp instr_Bne_Addsp \
  instr_Bne_Strx instr_Bne_Ldrx instr_Bne_Adr instr_Bne_Blr instr_Blo_Vector \
  instr_Blo_Mul instr_Blo_Subsp instr_Blo_Addsp instr_Blo_Strx instr_Blo_Ldrx \
  instr_Blo_Adr instr_Blo_Blr instr_Vector_Mul instr_Vector_Subsp \
  instr_Vector_Addsp instr_Vector_Strx instr_Vector_Ldrx instr_Vector_Adr \
  instr_Vector_Blr instr_Mul_Subsp instr_Mul_Addsp instr_Mul_Strx \
  instr_Mul_Ldrx instr_Mul_Adr instr_Mul_Blr instr_Subsp_Addsp \
  instr_Subsp_Strx instr_Subsp_Ldrx instr_Subsp_Adr instr_Subsp_Blr \
  instr_Addsp_Strx instr_Addsp_Ldrx instr_Addsp_Adr instr_Addsp_Blr \
  instr_Strx_Ldrx instr_Strx_Adr instr_Strx_Blr instr_Ldrx_Adr instr_Ldrx_Blr \
  instr_Adr_Blr instr_Movz_inj instr_Mov_inj instr_Add_inj instr_Lsr8_inj \
  instr_Cmp_inj instr_CsetEq_inj instr_CsetLo_inj instr_Ldrb_inj \
  instr_Strb_inj instr_Cbz_inj instr_Branch_inj instr_Addi_inj instr_Subi_inj \
  instr_Bne_inj instr_Blo_inj instr_Vector_inj instr_Mul_inj instr_Subsp_inj \
  instr_Addsp_inj instr_Strx_inj instr_Ldrx_inj instr_Adr_inj instr_Blr_inj \
  instr_induct mach_Mach_inj mach_induct bytes_End_Byte bytes_Byte_inj \
  bytes_induct code_Nil_Cons code_Cons_inj code_induct UPDATE_def DIFF_def \
  splice_def slice_def aval_def bval_def asafe_def bsafe_def fits_def \
  exec_rule1 exec_rule2 exec_rule3 exec_rule4 exec_rule5 exec_rule6 exec_rule7 \
  exec_rule8 exec_rule9 exec_rule10 exec_induct wp_def vc_def verified_def \
  total_def deterministic soundness readable_def lend_def share_def acheck_def \
  bcheck_def ccheck_def view_def amem_def bmem_def mexec_rule1 mexec_rule2 \
  mexec_rule3 mexec_rule4 mexec_rule5 mexec_rule6 mexec_rule7 mexec_rule8 \
  mexec_rule9 mexec_rule10 mexec_induct matches_def apart_def allowed_def \
  owned_def kept_def borrow_sound WADD_def WSUB_def WMUL_def MIN_def MINV_def \
  lanes_def setv_def vgo_def store_def load_def go_def reg_def sext_def \
  decode_def word_def aligned_def fetch_def loaded_def dstep_def runs_rule1 \
  runs_rule2 runs_induct untouched_def saved_def lens_def BACK_def app_def \
  size_def installed_def acomp_def bcomp_def ccomp_def scalar_def layout_def \
  afits_def bfits_def cfits_def func_def func_correct spec_equal_def \
  spec_matches_def spec_be32_def pel_same_requires_def pel_same_ensures_def \
  pel_same_machine_def pel_same_size_def pel_same_machine_code \
  pel_common_prefix_requires_def pel_common_prefix_ensures_def \
  pel_common_prefix_machine_def pel_common_prefix_size_def \
  pel_common_prefix_machine_code pel_starts_at_requires_def \
  pel_starts_at_ensures_def pel_starts_at_machine_def pel_starts_at_size_def \
  pel_starts_at_machine_code pel_get_u32_requires_def pel_get_u32_ensures_def \
  pel_get_u32_machine_def pel_get_u32_size_def pel_get_u32_machine_code \
  pel_put_u32_requires_def pel_put_u32_ensures_def pel_put_u32_machine_def \
  pel_put_u32_size_def pel_put_u32_machine_code pel_round_trip_requires_def \
  pel_round_trip_ensures_def pel_round_trip_machine_def \
  pel_round_trip_size_def pel_round_trip_machine_code
$guard python3 -I hol/check.py build/lowered.holproof \
  pel_same_machine build/pel_same.bin \
  pel_common_prefix_machine build/pel_common_prefix.bin \
  pel_starts_at_machine build/pel_starts_at.bin \
  pel_get_u32_machine build/pel_get_u32.bin \
  pel_put_u32_machine build/pel_put_u32.bin \
  pel_round_trip_machine build/pel_round_trip.bin
for name in pel_same pel_common_prefix pel_starts_at \
  pel_get_u32 pel_put_u32 pel_round_trip; do
  ./target/release/pel-cpu run $name build/$name.bin
done
if ! wait $modules; then
  cat build/modules.log
  exit 1
fi
cat build/modules.log
for name in one two; do
  ./target/release/pel-cpu run pel_common_len build/modules/$name.bin
done
./target/release/pel-cpu sample 20 build/cpu.thy
mlib="--use build/modules/base.lib --use build/modules/arm.lib --use build/modules/machine.lib --use build/modules/decoding.lib"
$guard ./target/release/pel-prover $mlib build/cpu.thy --export build/cpu.holproof
PEL_MODEL="$(pwd)/build/modules" sh hol/projects.sh
