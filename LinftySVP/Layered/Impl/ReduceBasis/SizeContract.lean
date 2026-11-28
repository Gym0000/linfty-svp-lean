import LinftySVP.Layered.Impl.ReduceBasis.SizeTable
import LinftySVP.Layered.Impl.ReduceBasis.ArrayContract

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SizePass
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open private Gram.limitKey from LinftySVP.Layered.Impl.ReduceBasis.GramContract
open private Gram.index_lt from LinftySVP.Layered.Impl.ReduceBasis.GramLayout

def owned (p m d : ℕ) := Finset.Icc 10 256 ∪ Finset.Ico p (limit p m d)

theorem bounds {p m d} (hp : 257 < p) (bg : Store) (k : Gram.Key m d ⊕ Key m d) :
    p≤(layout p m d hp bg).addr k ∧ (layout p m d hp bg).addr k+1 < limit p m d := by
  cases k with
  | inl g =>
    have b := Gram.limitKey hp g
    have a : p≤(Gram.layout p m d hp).addr g := Nat.le_add_right ..
    change _≤(Gram.layout p m d hp).addr g ∧ (Gram.layout p m d hp).addr g+1 < _
    dsimp [limit,baseR,baseU,baseC]; omega
  | inr v =>
    have start : p≤baseC p m d := by dsimp [baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
    change p≤baseC p m d+2*offset v ∧ baseC p m d+2*offset v+1 < _
    cases v with
    | coeff i => dsimp [limit,baseR,baseU,offset]; omega
    | change i j | output i j => have := Gram.index_lt i j; dsimp [limit,baseR,baseU,offset]; omega

theorem cover {p m d} (hp : 257 < p) (bg : Store) : Covers (owned p m d) (layout p m d hp bg) := by
  constructor
  · rintro (i|k|k)
    · have := i.high; have := i.reg.isLt; simp [Layout.physical,owned]; omega
    all_goals have b := bounds hp bg k; simp [Layout.physical,owned]; omega
  · intro i hi; simp [owned,temps,show ctl=256 from rfl] at *; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SizePass
