import RISCV.SailPure
import RISCV.Skeleton
import RISCV.FreeM

/-!
  Proofs of the equivalence between monadic and monad-free Sail specifications.
  Ordered as in https://docs.riscv.org/reference/isa/unpriv/rv64.html
-/

open LeanRV64D.Functions
open LeanRV64D

/-! # RV64I Base Integer Instruction Set -/

theorem utype_lui_eq (imm : BitVec 20) (rd : regidx) :
    execute_Make_instruction_U (.UTYPE (imm, rd, uop.LUI)) = skeleton_utype_lui imm rd
    (fun imm' pc => SailRV64.utype imm' pc uop.LUI) := by
  simp only [execute_Make_instruction_U, sign_extend, Sail.BitVec.signExtend, Nat.reduceAdd,
    bind_pure_comp, pure_bind, skeleton_utype_lui, imp_self, implies_true,
    map_inj_right_of_nonempty]
  rfl

theorem utype_auipc_eq (imm : BitVec 20) (rd : regidx) :
    execute_Make_instruction_U (.UTYPE (imm, rd, uop.AUIPC)) = skeleton_utype_auipc imm rd
    (fun imm' pc => SailRV64.utype imm' pc uop.AUIPC) := by
  simp [execute_Make_instruction_U, skeleton_utype_auipc, SailRV64.utype]

theorem itype_addi_eq (imm : BitVec 12) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_I (.ITYPE (imm, rs1, rd, iop.ADDI))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.itype imm val1 iop.ADDI) := by
  simp [execute_Make_instruction_I, SailRV64.itype, skeleton_unary]

theorem itype_slti_eq (imm : BitVec 12) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_I (.ITYPE (imm, rs1, rd, iop.SLTI))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.itype imm val1 iop.SLTI) := by
  simp [execute_Make_instruction_I, SailRV64.itype, skeleton_unary]

theorem itype_sltiu_eq (imm : BitVec 12) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_I (.ITYPE (imm, rs1, rd, iop.SLTIU))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.itype imm val1 iop.SLTIU) := by
  simp [execute_Make_instruction_I, SailRV64.itype, skeleton_unary]

theorem itype_andi_eq (imm : BitVec 12) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_I (.ITYPE (imm, rs1, rd, iop.ANDI))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.itype imm val1 iop.ANDI) := by
  simp [execute_Make_instruction_I, SailRV64.itype, skeleton_unary]

theorem itype_ori_eq (imm : BitVec 12) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_I (.ITYPE (imm, rs1, rd, iop.ORI))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.itype imm val1 iop.ORI) := by
  simp [execute_Make_instruction_I, SailRV64.itype, skeleton_unary]

theorem itype_xori_eq (imm : BitVec 12) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_I (.ITYPE (imm, rs1, rd, iop.XORI))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.itype imm val1 iop.XORI) := by
  simp [execute_Make_instruction_I, SailRV64.itype, skeleton_unary]

theorem addiw_eq (imm : BitVec 12) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_A (.ADDIW (imm, rs1, rd)) = skeleton_unary rs1 rd (SailRV64.addiw imm) := by
  simp [execute_Make_instruction_A, skeleton_unary, SailRV64.addiw]

theorem shiftiop_slli_eq (shamt : BitVec 6) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_S (.SHIFTIOP (shamt, rs1, rd, sop.SLLI))
    = skeleton_unary rs1 rd (fun val => SailRV64.shiftiop shamt sop.SLLI val) := by
  have hf : (fun a : BitVec 64 => (fun _ => RETIRE_SUCCESS) <$> wX_bits rd (a <<< shamt))
          = (fun a : BitVec 64 => (fun _ => RETIRE_SUCCESS) <$> wX_bits rd (a <<< shamt.toNat)) := by
    funext a; rw [BitVec.shiftLeft_eq']
  have he : BitVec.extractLsb 5 0 shamt = BitVec.setWidth 6 shamt := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb_toNat, Nat.shiftRight_zero, BitVec.toNat_setWidth]
  simp [execute_Make_instruction_S, Sail.shift_bits_left, LeanRV64D.Functions.log2_xlen,
    Sail.BitVec.extractLsb, skeleton_unary, SailRV64.shiftiop, he]
  exact congrArg (rX_bits rs1 >>= ·) hf

theorem shiftiop_srli_eq (shamt : BitVec 6) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_S (.SHIFTIOP (shamt, rs1, rd, sop.SRLI))
    = skeleton_unary rs1 rd (fun val => SailRV64.shiftiop shamt sop.SRLI val) := by
  have hf : (fun a : BitVec 64 => (fun _ => RETIRE_SUCCESS) <$> wX_bits rd (a >>> shamt))
          = (fun a : BitVec 64 => (fun _ => RETIRE_SUCCESS) <$> wX_bits rd (a >>> shamt.toNat)) := by
    funext a; rw [BitVec.ushiftRight_eq']
  have he : BitVec.extractLsb 5 0 shamt = BitVec.setWidth 6 shamt := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb_toNat, Nat.shiftRight_zero, BitVec.toNat_setWidth]
  simp [execute_Make_instruction_S, Sail.shift_bits_right, LeanRV64D.Functions.log2_xlen,
    Sail.BitVec.extractLsb, skeleton_unary, SailRV64.shiftiop, he]
  exact congrArg (rX_bits rs1 >>= ·) hf

theorem shiftiop_srai_eq (shamt : BitVec 6) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_S (.SHIFTIOP (shamt, rs1, rd, sop.SRAI))
    = skeleton_unary rs1 rd (fun val => SailRV64.shiftiop shamt sop.SRAI val) := by
  simp [execute_Make_instruction_S, shift_bits_right_arith, LeanRV64D.Functions.log2_xlen,
    Sail.BitVec.extractLsb, skeleton_unary, SailRV64.shiftiop]
  congr
  ext a
  congr
  bv_decide

theorem rtype_add_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPE (rs2, rs1, rd, rop.ADD))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.ADD val2 val1) := by
  simp [execute_Make_instruction_R, skeleton_binary, SailRV64.rtype]

theorem rtype_sub_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPE (rs2, rs1, rd, rop.SUB))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.SUB val2 val1) := by
  simp [execute_Make_instruction_R, skeleton_binary, SailRV64.rtype]

theorem rtype_sll_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPE (rs2, rs1, rd, rop.SLL))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.SLL val2 val1) := by
  simp [execute_Make_instruction_R, skeleton_binary, SailRV64.rtype]

theorem rtype_slt_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPE (rs2, rs1, rd, rop.SLT))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.SLT val2 val1) := by
  simp [execute_Make_instruction_R, skeleton_binary, SailRV64.rtype]

theorem rtype_sltu_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPE (rs2, rs1, rd, rop.SLTU))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.SLTU val2 val1) := by
  simp [execute_Make_instruction_R, skeleton_binary, SailRV64.rtype]

theorem rtype_xor_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPE (rs2, rs1, rd, rop.XOR))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.XOR val2 val1) := by
  simp [execute_Make_instruction_R, skeleton_binary, SailRV64.rtype]

theorem rtype_srl_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPE (rs2, rs1, rd, rop.SRL))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.SRL val2 val1) := by
  simp [execute_Make_instruction_R, skeleton_binary, SailRV64.rtype]

theorem rtype_sra_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPE (rs2, rs1, rd, rop.SRA))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.SRA val2 val1) := by
  simp [execute_Make_instruction_R, skeleton_binary, SailRV64.rtype]

theorem rtype_or_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPE (rs2, rs1, rd, rop.OR))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.OR val2 val1) := by
  simp [execute_Make_instruction_R, skeleton_binary, SailRV64.rtype]

theorem rtype_and_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPE (rs2, rs1, rd, rop.AND))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.rtype rop.AND val2 val1) := by
  simp [execute_Make_instruction_R, skeleton_binary, SailRV64.rtype]

theorem shiftiwop_slliw_eq (shamt : BitVec 5) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_S (.SHIFTIWOP (shamt, rs1, rd, sopw.SLLIW))
    = skeleton_unary rs1 rd (fun val => SailRV64.shiftiwop shamt sopw.SLLIW val) := by
  simp [execute_Make_instruction_S, skeleton_unary, SailRV64.shiftiwop]

theorem shiftiwop_srliw_eq (shamt : BitVec 5) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_S (.SHIFTIWOP (shamt, rs1, rd, sopw.SRLIW))
    = skeleton_unary rs1 rd (fun val => SailRV64.shiftiwop shamt sopw.SRLIW val) := by
  simp [execute_Make_instruction_S, skeleton_unary, SailRV64.shiftiwop]

theorem shiftiwop_sraiw_eq (shamt : BitVec 5) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_S (.SHIFTIWOP (shamt, rs1, rd, sopw.SRAIW))
    = skeleton_unary rs1 rd (fun val => SailRV64.shiftiwop shamt sopw.SRAIW val) := by
  simp [execute_Make_instruction_S, skeleton_unary, SailRV64.shiftiwop]

theorem rtypew_add_eq (rs1 : regidx) (rs2 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPEW (rs2, rs1, rd, ropw.ADDW))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.rtypew ropw.ADDW val2 val1) := by rfl

theorem rtypew_sub_eq (rs1 : regidx) (rs2 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPEW (rs2, rs1, rd, ropw.SUBW))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.rtypew ropw.SUBW val2 val1) := by rfl

theorem rtypew_sllw_eq (rs1 : regidx) (rs2 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPEW (rs2, rs1, rd, ropw.SLLW))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.rtypew ropw.SLLW val2 val1) := by rfl

theorem rtypew_srlw_eq (rs1 : regidx) (rs2 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPEW (rs2, rs1, rd, ropw.SRLW))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.rtypew ropw.SRLW val2 val1) := by rfl

theorem rtypew_sraw_eq (rs1 : regidx) (rs2 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPEW (rs2, rs1, rd, ropw.SRAW))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.rtypew ropw.SRAW val2 val1) := by rfl

/-! # M Extension for Integer Multiplication and Division -/


theorem rem_unsigned_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.REM (rs2, rs1, rd, true))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.rem true val2 val1) := rfl

theorem rem_signed_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.REM (rs2, rs1, rd, false))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.rem false val2 val1) := rfl

theorem remw_unsigned_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.REMW (rs2, rs1, rd, true))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.remw true val2 val1) := rfl

theorem remw_signed_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.REMW (rs2, rs1, rd, false))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.remw false val2 val1) := rfl

theorem mulw_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_M (.MULW (rs2, rs1, rd))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.mulw val2 val1) := by rfl

theorem mul_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_M (.MUL (rs2, rs1, rd, op))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.mul val2 val1 op) := by rfl


theorem div_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_D (.DIV (rs2, rs1, rd, is_unsigned))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.div val2 val1 is_unsigned) := rfl

theorem divw_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_D (.DIVW (rs2, rs1, rd, is_unsigned))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.divw val2 val1 is_unsigned) := rfl

/-! # "B" Extension for Bit Manipulation -/

/-! ## Zba: Address generation -/

theorem zba_rtypeuw_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) (shamt : BitVec 2):
    execute_Make_instruction_Z (.ZBA_RTYPEUW (rs2, rs1, rd, shamt))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.zba_rtypeuw val2 val1 shamt) := by
  simp [execute_Make_instruction_Z, skeleton_binary, SailRV64.zba_rtypeuw]

theorem zba_rtype_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) (shamt : BitVec 2):
    execute_Make_instruction_Z (.ZBA_RTYPE (rs2, rs1, rd, shamt))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.zba_rtype val2 val1 shamt) := by
  simp [execute_Make_instruction_Z, skeleton_binary, SailRV64.zba_rtype]

theorem zba_slliuw_eq (rs1 : regidx) (rd : regidx) (shamt: BitVec 6) :
    execute_Make_instruction_S (.SLLIUW (shamt, rs1, rd))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.zba_slliuw shamt val1) := by
  simp [execute_Make_instruction_S, skeleton_unary, SailRV64.zba_slliuw]

/-! ## Zbb: Basic bit-manipulation -/

theorem zbb_rtype_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_Z (.ZBB_RTYPE (rs2, rs1, rd, op))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.zbb_rtype val2 val1 op) := by
  cases op <;> simp [execute_Make_instruction_Z, skeleton_binary, SailRV64.zbb_rtype,
    LeanRV64D.Functions.log2_xlen]

/-- Sail's low 32 bits of a 64-bit value are its truncation to 32 bits. -/
theorem extractLsb_31_0 (x : BitVec 64) : Sail.BitVec.extractLsb x 31 0 = BitVec.setWidth 32 x := by
  ext i
  simp [Sail.BitVec.extractLsb]

theorem zbb_rtypew_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_Z (.ZBB_RTYPEW (rs2, rs1, rd, op))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.zbb_rtypew val2 val1 op) := by
  cases op <;> simp [execute_Make_instruction_Z, skeleton_binary, SailRV64.zbb_rtypew,
    extractLsb_31_0]

theorem zbb_extop_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_Z (.ZBB_EXTOP (rs1, rd, op))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.zbb_extop val1 op) := by
  cases op <;> simp [execute_Make_instruction_Z, skeleton_unary, SailRV64.zbb_extop]

theorem zbb_clz_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_C (.CLZ (rs1, rd))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.zbb_clz val1) := by rfl

theorem zbb_clzw_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_C (.CLZW (rs1, rd))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.zbb_clzw val1) := by rfl

theorem zbb_ctz_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_C (.CTZ (rs1, rd))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.zbb_ctz val1) := by rfl

theorem zbb_ctzw_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_C (.CTZW (rs1, rd))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.zbb_ctzw val1) := by rfl

/-- A Sail `IntRange` loop whose body is always `pure` (under an invariant `P`) equals
  the corresponding pure loop. -/
theorem IntRange.forIn'_loop_eq_pure {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (range : IntRange) (P : Int → β → Prop)
    (f : (i : Int) → i ∈ range → β → m (ForInStep β)) (g : (i : Int) → i ∈ range → β → β)
    (hf : ∀ i h b, P i b → f i h b = pure (.yield (g i h b)))
    (hP : ∀ i h b, P i b → P (i + range.step) (g i h b))
    (b : β) (i : Int) (hs : (i - range.start) % range.step = 0) (hb : P i b) :
    IntRange.forIn'.loop range f b i hs
      = pure (IntRange.forIn'.loop (m := Id) range (fun i h b => pure (.yield (g i h b))) b i hs).run := by
  induction b, i, hs using IntRange.forIn'.loop.induct range with
  | case1 b i hs hmem ih =>
    rw [IntRange.forIn'.loop, IntRange.forIn'.loop]
    simp only [hmem, ↓reduceDIte, hf i hmem b hb, pure_bind]
    exact ih _ (hP i hmem b hb)
  | case2 b i hs hmem =>
    rw [IntRange.forIn'.loop, IntRange.forIn'.loop]
    simp [hmem]

/-- A Sail `IntRange` loop whose body is `pure` equals the corresponding pure loop. -/
theorem IntRange.forIn'_loop_pure_body {m : Type u → Type v} [Monad m] [LawfulMonad m]
    (range : IntRange) (g : (i : Int) → i ∈ range → β → β)
    (b : β) (i : Int) (hs : (i - range.start) % range.step = 0) :
    IntRange.forIn'.loop (m := m) range (fun i h b => pure (.yield (g i h b))) b i hs
      = pure (IntRange.forIn'.loop (m := Id) range (fun i h b => pure (.yield (g i h b))) b i hs).run :=
  IntRange.forIn'_loop_eq_pure range (fun _ _ => True) _ g (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => trivial) b i hs trivial

theorem zbb_cpop_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_C (.CPOP (rs1, rd))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.zbb_cpop val1) := by
  unfold execute_Make_instruction_C SailRV64.zbb_cpop count_ones SailRV64.count_ones_pure skeleton_unary
  simp only [Int.cast_ofNat_Int, Int.reduceSub, beq_iff_eq, bind_pure_comp, map_pure,
    Functor.map_map, Int.toNat_natCast_add_one, bind_pure]
  congr
  funext x
  simp only [forIn, forIn', IntRange.forIn']
  rw [IntRange.forIn'_loop_eq_pure (m := SailM) _ (fun i (b : Nat) => 0 ≤ i ∧ (b : Int) ≤ i)
    (g := fun i _ r => if Sail.BitVec.access x i.toNat = 1#1 then r + 1 else r)]
  · simp
  · intro i h b hb
    simp only [Membership.mem] at h
    split
    · have : (b : Int) + 1 ≤ 64 := by simp at h; omega
      simp [Sail.ArchSem.PreSail.sail_assert, this]
      rfl
    · rfl
  · intros
    simp
    split <;> omega
  · simp

theorem zbb_cpopw_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_C (.CPOPW (rs1, rd))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.zbb_cpopw val1) := by
  unfold execute_Make_instruction_C SailRV64.zbb_cpopw count_ones SailRV64.count_ones_pure skeleton_unary
  simp only [beq_iff_eq, bind_pure_comp, map_pure, Functor.map_map, Int.toNat_natCast_add_one,
    bind_pure]
  congr
  funext x
  simp only [forIn, forIn', IntRange.forIn']
  rw [IntRange.forIn'_loop_eq_pure (m := SailM) _ (fun i (b : Nat) => 0 ≤ i ∧ (b : Int) ≤ i)
    (g := fun i _ r =>
      if Sail.BitVec.access (Sail.BitVec.extractLsb x 31 0) i.toNat = 1#1 then r + 1 else r)]
  · simp
  · intro i h b hb
    simp only [Membership.mem] at h
    split
    · have : (b : Int) + 1 ≤ 32 := by simp at h; omega
      simp [Sail.ArchSem.PreSail.sail_assert, this]
      rfl
    · rfl
  · intro i h b hb
    simp
    split <;> omega
  · simp

theorem zbb_orcb_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_O (.ORCB (rs1, rd))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.zbb_orcb val1) := by
  unfold execute_Make_instruction_O SailRV64.zbb_orcb skeleton_unary
  simp only [forIn, forIn', IntRange.forIn', bind_pure, pure_bind]
  congr 1
  funext x
  rw [IntRange.forIn'_loop_pure_body, pure_bind]

theorem zbb_rev8_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.REV8 (rs1, rd))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.zbb_rev8 val1) := by rfl

theorem zbb_roriw_eq (shamt : BitVec 5) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RORIW (shamt, rs1, rd))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.zbb_roriw shamt val1) := by rfl

theorem zbb_rori_eq (shamt : BitVec 6) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RORI (shamt, rs1, rd))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.zbb_rori shamt val1) := by rfl

/-! ## Zbc: Carry-less multiplication -/

/-! ## Zbs: Single-bit instructions -/

theorem zbs_rtype_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_Z (.ZBS_RTYPE (rs2, rs1, rd, op))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.zbs_rtype val2 val1 op) := by
  cases op <;> simp [execute_Make_instruction_Z, skeleton_binary, SailRV64.zbs_rtype]

theorem zbs_iop_eq (shamt : BitVec 6) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_Z (.ZBS_IOP (shamt, rs1, rd, op))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.zbs_iop shamt val1 op) := by
  cases op <;> simp [execute_Make_instruction_Z, skeleton_unary, SailRV64.zbs_iop]

/-! ## Zbkb: Bit-manipulation for Cryptography-/

theorem zbkb_rtype_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_Z (.ZBKB_RTYPE (rs2, rs1, rd, op))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.zbkb_rtype val2 val1 op) := by
  cases op <;> simp [execute_Make_instruction_Z, skeleton_binary, SailRV64.zbkb_rtype]

theorem zbkb_packw_eq (rs2 : regidx) (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_Z (.ZBKB_PACKW (rs2, rs1, rd))
    = skeleton_binary rs2 rs1 rd (fun val1 val2 => SailRV64.zbkb_packw val2 val1) := by
  simp [execute_Make_instruction_Z, skeleton_binary, SailRV64.zbkb_packw,
    Sail.ArchSem.PreSail.sail_assert, LeanRV64D.Functions.xlen]

theorem zbkb_brev8_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_B (.BREV8 (rs1, rd))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.zbkb_brev8 val1) := by rfl

/-! ## Zbkc: Carry-less multiplication for Cryptography -/

/-! ## Zbkx: Carry-less multiplication for Cryptography -/

/-! # "Zicond" Extension for Integer Conditional Operations

`czero.eqz` and `czero.nez` read `rs2`, and `rs1` only when the condition fails; their skeleton reads
both. As programs of effects they differ, and they agree only once register reads are interpreted
as reads of a state, which leaves it unchanged. Their equivalence waits for that interpreter. -/

/-! # Pseudo-instructions -/

theorem rX_bits_zreg : rX_bits zreg = pure (zeros (n := 64)) := by rfl

theorem mv_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_I (.ITYPE (0#12, rs1, rd, iop.ADDI))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.mv val1) := by
  simp [execute_Make_instruction_I, skeleton_unary, SailRV64.mv, SailRV64.itype]

theorem neg_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPE (rs1, zreg, rd, rop.SUB))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.neg val1) := by
  simp [execute_Make_instruction_R, skeleton_unary, SailRV64.neg, SailRV64.rtype, rX_bits_zreg]

theorem negw_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPEW (rs1, zreg, rd, ropw.SUBW))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.negw val1) := by rfl

theorem not_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_I (.ITYPE (0xFFF#12, rs1, rd, iop.XORI))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.not val1) := by
  simp [execute_Make_instruction_I, skeleton_unary, SailRV64.not, SailRV64.itype]

theorem seqz_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_I (.ITYPE (1#12, rs1, rd, iop.SLTIU))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.seqz val1) := by
  simp [execute_Make_instruction_I, skeleton_unary, SailRV64.seqz, SailRV64.itype]

theorem snez_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPE (rs1, zreg, rd, rop.SLTU))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.snez val1) := by
  simp [execute_Make_instruction_R, skeleton_unary, SailRV64.snez, SailRV64.rtype, rX_bits_zreg]

theorem sltz_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPE (zreg, rs1, rd, rop.SLT))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.sltz val1) := by
  simp [execute_Make_instruction_R, skeleton_unary, SailRV64.sltz, SailRV64.rtype, rX_bits_zreg]

theorem sgtz_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_R (.RTYPE (rs1, zreg, rd, rop.SLT))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.sgtz val1) := by
  simp [execute_Make_instruction_R, skeleton_unary, SailRV64.sgtz, SailRV64.rtype, rX_bits_zreg]

theorem sextw_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_A (.ADDIW (0#12, rs1, rd))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.sextw val1) := by
  simp [execute_Make_instruction_A, skeleton_unary, SailRV64.sextw, SailRV64.addiw]

theorem zextb_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_I (.ITYPE (0xFF#12, rs1, rd, iop.ANDI))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.zextb val1) := by
  simp [execute_Make_instruction_I, skeleton_unary, SailRV64.zextb, SailRV64.itype]

theorem zextw_eq (rs1 : regidx) (rd : regidx) :
    execute_Make_instruction_Z (.ZBA_RTYPEUW (zreg, rs1, rd, 0#2))
    = skeleton_unary rs1 rd (fun val1 => SailRV64.zextw val1) := by
  simp [execute_Make_instruction_Z, skeleton_unary, SailRV64.zextw, SailRV64.zba_rtypeuw,
    rX_bits_zreg]

