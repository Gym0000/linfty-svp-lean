import LinftySVP.Layered.Impl.ReduceBasis.MVScorePath

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel FasterSVP.GDD26

/-- Score with the dedicated zero register as the target pointer. This is
the exact entry used by layer tests, signed-key sorting and final selection. -/
theorem origin_score_path {m d} (B : Mat m d) (z : Coeff d) (zr : R) {p s zp v}
    (matrix : BasisAt B p s v) (vec : CoeffAt v zp z) (zReg : v zr.val=(zp : ℤ))
    (lit : Literals v) (zh : 110≤zr.val) :
    ∃ u, Physical (scoreCode zero zr) v u ∧ SameOutside (locals 110) v u ∧ Rational.Pair u 108 (C5.score B 0 z) := by
  apply scoreRows B 0 z zero zr matrix.height lit
  intro i a fr ix
  obtain ⟨b,mul,ab,pos⟩ := positionRow_path B z i p s zp 100 zr (by decide) (by omega) a
    (matrix.keep (by decide) fr) (vec.keep (by decide) fr) ((fr _ (outside_reg _ zh)).trans zReg) ix (local_literals fr lit)
  have lb := local_literals ab (local_literals fr lit)
  obtain ⟨c,load,bc,q⟩ := getQ_path 102 zero 100 b 0 i.val 0 (by decide) (by decide) (by decide) lb.1
    ((ab _ (by decide)).trans ix) lb.2.1 (Or.inl ⟨rfl,rfl⟩)
  exact ⟨b,c,mul,load,ab,bc,keepPair bc (by decide) (by decide) pos,q⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
