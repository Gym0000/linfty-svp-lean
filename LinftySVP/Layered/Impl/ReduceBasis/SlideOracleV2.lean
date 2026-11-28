import LinftySVP.Layered.Impl.ReduceBasis.SlideOracle

/-! C5's internal MV call. The basis and the address determine the reservation
before the window and the completion of the entry memory are quantified. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit ArrayKernel C5
open FasterSVP.GDD26 (FullColRank size)
open ArrayAudit (facts)

structure Admissible {m d : ℕ} (B : Mat m d) : Prop where
  positive : 0 < d
  columns_le_rows : d ≤ m
  independent : FullColRank B

/-- Half an arithmetic debit at the width of the actual query input.
The bits argument is the length of the frozen matrix encoding. -/
def overhead (m d encodedBits : ℕ) := 32 * (m + d + encodedBits + 1 + 2)^8

def extra {m d : ℕ} (B : Mat m d) := overhead m d (size B)

theorem extra_eq {m d : ℕ} (B : Mat m d) : extra B = 32 * (width B + 2)^8 := rfl

theorem twice_extra_le {m d : ℕ} (B : Mat m d) {W : ℕ} (h : width B ≤ W) :
    extra B + extra B ≤ arithmeticFee W := by
  rw [extra_eq]
  change _ ≤ 64 * (W + 2)^8
  have le := Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) 8)
  omega

structure Interface (o : Oracle) where
  code : Text
  area : ∀ {m d}, ℕ → Mat m d → MVTrace.Area
  budget : ∀ {m d}, ℕ → Mat m d → Budget
  heap : ∀ {p m d} (B : Mat m d), 257 < p → p + 2*m*d ≤ (area p B).lo
  returns : ∀ {m d} (p : ℕ) (B : Mat m d), Admissible B → 257 < p →
    ∀ w, (budget p B).fits w → ∀ u : Memory, Represents (facts (MV.Rank.seed p B)) u →
    ∃ v j, Steps w code u v j ∧ j ≤ (budget p B).steps ∧ j ≤ (query o B).work + extra B ∧
      SameOutside (area p B).cells u v ∧ SlideOracle.Borrow (area p B) d v ∧
      SlideOracle.decode v d = o B ∧ v SlideOracle.totalWork = ((o B).work : ℤ) ∧
      v MV.peak.val = ((o B).peak : ℤ)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
