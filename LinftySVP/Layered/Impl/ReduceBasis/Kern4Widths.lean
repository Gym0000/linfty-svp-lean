import LinftySVP.Layered.Impl.ReduceBasis.Kern3Widths

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26
open private LLLCache.broad from LinftySVP.Layered.Impl.ReduceBasis.LLLChoice

/-- Initial Gram data use the caller's width W. All other fields concern the
actual layout, cleared potential and initial ledger. -/
structure StartOperands (T X p m d W : ℕ) (B : Mat m d) : Prop where
  room : Kern3.addressTop p m d ≤ T
  address : T.size ≤ X
  rows : m ≤ T
  gram : GramWidth B W
  operands : Widths m W X
  denominator : (C5.denominator B).size ≤ X
  potential : Kern3.PotentialWidths B (SlideLLL.potentialWidth B)
  product : 2 * SlideLLL.potentialWidth B + 1 ≤ X
  initial : (LLL.initialWidth B).size ≤ X
  ledger : (1 + arithmeticFee (LLL.initialWidth B)).size ≤ X

/-- For callers whose address reservation already covers the fuel value. -/
structure StartWidths₂ (T X p m d W : ℕ) (B : Mat m d) : Prop extends StartOperands T X p m d W B where
  fuel : LLL.initialFuel B ≤ T

/-- The loop counter occupies one word. -/
structure StartWidths₃ (T X p m d W : ℕ) (B : Mat m d) : Prop extends StartOperands T X p m d W B where
  fuel : (LLL.initialFuel B).size ≤ X

theorem StartWidths₂.toWordFuel {T X p m d W} {B : Mat m d} (s : StartWidths₂ T X p m d W B) :
    StartWidths₃ T X p m d W B :=
  ⟨s.toStartOperands, (Nat.size_le_size s.fuel).trans s.address⟩

/-- Maximum numerator or denominator width of the three actual cache entries
per adjacent pair. The empty cache has width zero. -/
def lovaszWidth {m d} (B : Mat m d) := LLLCache.broad (BadPair.rows B)

theorem lovaszWidth_le {m d W} {B : Mat m d} (gram : GramWidth B W) : lovaszWidth B ≤ W :=
  C5.Widths.cache_width B gram

/-- Widths used to rebuild the cache and compare adjacent columns after the size pass. -/
structure ChooseWidths₂ (X W : ℕ) {m d : ℕ} (A : Mat m d) : Prop where
  gram : GramWidth (reduceSuffix A 0) W
  operands : Widths m W X
  lovasz : 5 * lovaszWidth (reduceSuffix A 0) + 5 ≤ X

/-- Gram, size-pass and transform widths can be chosen independently at every visit. -/
abbrev VisitBounds₂ (X : ℕ) {m d : ℕ} (B : Mat m d) : Prop :=
  ∀ (n : ℕ) (A : Mat m d) (U : Change d) (ops pk : ℕ), Visit B (n+1) A U ops pk →
    (∃ W, ChooseWidths₂ X W A) ∧ ∃ W W', VisitWidths X W W' B A U ops pk

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
