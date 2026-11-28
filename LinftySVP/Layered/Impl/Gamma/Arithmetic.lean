import LinftySVP.Layered.Impl.ReduceBasis.Bezout

/-! The integer kernels for the canonical pivot column. -/

namespace LinftySVP.Layered.Main.Impl.Gamma.Arithmetic

open Algorithm Structured Kit

def normalizationWrites : Finset ℕ := ReduceBasis.Bezout.writes ∪ {22, 23}

/-- Normalize the signed numerator in register 20 and positive denominator in
register 21. Registers 22 and 23 receive the canonical words. -/
def normalize : Text :=
  .seq ReduceBasis.Bezout.code (block [.ediv 22 20 33, .ediv 23 21 33])

theorem normalize_run {w : Window} {m : Memory} (num : ℤ) (den K : ℕ) (hd : 0 < den)
    (numerator : m 20 = num) (denominator : m 21 = den)
    (bn : num.natAbs ≤ K) (bd : den ≤ K) (room : ctl < w.hi)
    (width : K.size ≤ (w.env 0).width) :
    ∃ u k, Steps w normalize m u k ∧ k ≤ 24 + 30*num.natAbs.size ∧
      SameOutside normalizationWrites m u ∧
      u 22 = (Rat.normalize num den hd.ne').num ∧
      u 23 = ((Rat.normalize num den hd.ne').den : ℤ) := by
  have bden : (den : ℤ).natAbs ≤ K := by simpa using bd
  obtain ⟨v, k, path, count, same, gcd, _, _, _, _⟩ :=
    ReduceBasis.Bezout.run (w := w) num den K numerator denominator bn bden
      (hd.trans_le bd) room width
  have vn := (same 20 (by decide)).trans numerator
  have vd := (same 21 (by decide)).trans denominator
  have vg : v 33 = (num.natAbs.gcd den : ℤ) := by
    simpa [Int.gcd] using gcd
  have word (x : ℤ) (hx : x.natAbs ≤ K) : bits x ≤ (w.env 0).width :=
    (Nat.size_le_size hx).trans width
  have gWidth : addressBits (num.natAbs.gcd den) ≤ (w.env 0).width :=
    (Nat.size_le_size ((Nat.gcd_le_right _ hd).trans bd)).trans width
  have denWidth : addressBits den ≤ (w.env 0).width := word _ bden
  let ops : Ops := [.ediv 22 20 33, .ediv 23 21 33]
  have safe : safeBlock w ops v := by
    simp [ops, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval,
      Finsupp.update_apply, operands, memoryAddresses, vn, vd, vg, word _ bn, denWidth,
      gWidth]
    change 256 < w.hi at room
    omega
  have touched : writesIn normalizationWrites ops v := by
    simp [ops, writesIn, normalizationWrites, Named.Op.lower, bank, Op.writeAddress]
  refine ⟨_, k+2, path.seq (Steps.block ops safe), by omega,
    (same.mono Finset.subset_union_left).trans (evalBlock_frame touched), ?_, ?_⟩
  · simp [ops, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, vn, vg,
      Rat.num_normalize]
  · simp [ops, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, vd, vg,
      Rat.den_normalize, Int.natCast_ediv]

/-- A row accumulator holds an unreduced numerator and denominator. An
accumulation step adds one input entry times its nonnegative modular lift. -/
def accumulate : Kit.Ops :=
  [.mul 60 54 56, .mul 60 60 59, .mul 58 58 55, .add 58 58 60, .mul 59 59 55]

def accumulateWrites : Finset ℕ := {58,59,60}

structure Accumulator (m : Memory) (num : ℤ) (den : ℕ) (q : ℚ) (v : ℕ) : Prop where
  sumNum : m 58 = num
  sumDen : m 59 = den
  entryNum : m 54 = q.num
  entryDen : m 55 = q.den
  lift : m 56 = v

/-- The block contains just the arithmetic of a single entry. The row scan
supplies and bounds these operands before calling it. -/
theorem accumulate_run {w : Window} {m : Memory} {num : ℤ} {den : ℕ} {q : ℚ} {v : ℕ}
    (entry : Accumulator m num den q v) (room : ctl < w.hi)
    (words : ∀ z ∈ [num, (den : ℤ), q.num, (q.den : ℤ), (v : ℤ),
      q.num * v, q.num * v * den, num * q.den], bits z ≤ (w.env 0).width) :
    let u := evalBlock accumulate m
    Steps w (block accumulate) m u 5 ∧ SameOutside accumulateWrites m u ∧
      u 58 = num * q.den + q.num * v * den ∧ u 59 = ((den*q.den : ℕ) : ℤ) := by
  have wn := words num (by simp)
  have wd : addressBits den ≤ (w.env 0).width := words (den : ℤ) (by simp)
  have wq := words q.num (by simp)
  have wqd : addressBits q.den ≤ (w.env 0).width := words (q.den : ℤ) (by simp [List.mem_cons])
  have wv : addressBits v ≤ (w.env 0).width := words (v : ℤ) (by simp [List.mem_cons])
  have wt := words (q.num * v) (by simp [List.mem_cons])
  have wt' := words (q.num * v * den) (by simp [List.mem_cons])
  have wa := words (num * q.den) (by simp [List.mem_cons])
  obtain ⟨en,ed,qn,qd,lv⟩ := entry
  have safe : safeBlock w accumulate m := by
    simp [accumulate, safeBlock, safeOp, Named.Op.lower, bank, Op.eval, Op.instruction,
      Finsupp.update_apply, memoryAddresses, operands, en, ed, qn, qd, lv, wn, wd, wq, wqd,
      wv, wt, wt', wa]
    change 256 < w.hi at room
    omega
  have touched : writesIn accumulateWrites accumulate m := by
    simp [accumulate, accumulateWrites, writesIn, Named.Op.lower, bank, Op.writeAddress]
  refine ⟨Steps.block _ safe, evalBlock_frame touched, ?_, ?_⟩
  all_goals simp [accumulate, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
    en, ed, qn, qd, lv]

theorem add_weighted_entry (num : ℤ) {den : ℕ} (denPos : 0 < den) (q : ℚ) (v : ℕ) :
    Rat.normalize (num * q.den + q.num * v * den) (den*q.den) (by positivity) =
      Rat.normalize num den denPos.ne' + q * (v : ℚ) := by
  simp only [Rat.normalize_eq_mkRat, Rat.mkRat_eq_div, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    Nat.cast_mul]
  calc
    _ = (num : ℚ) / den + ((q.num : ℚ) / q.den) * v := by field_simp
    _ = _ := by rw [q.num_div_den]

end LinftySVP.Layered.Main.Impl.Gamma.Arithmetic
