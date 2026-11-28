import LinftySVP.Layered.Proofs.C5.WidthsExplicitSelect
import LinftySVP.Layered.Impl.ReduceBasis.MVMetricWidthsV2

/-! Integral coordinates and residuals for the actual Voronoi walk. One
left inverse of the original basis bounds every visited coefficient. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.ModelWidths
open Algorithm Kit C5 SlideGramSize FasterSVP.GDD26 Preprocessing
open private C5.leftCoordinates C5.coordinates_left C5.coord_le_norm C5.digits_width C5.vectorWidth C5.facet_norm
  from LinftySVP.Layered.Proofs.C5.Cost

def digitBound (m d s b : ℕ) := 6*((inverseWidth d (s+s+m)+s+d)+(s+b)+m)+3

theorem digits_of_norm {m d s b} (B : Mat m d) (rk : FullColRank B) (ws : width B ≤ s) (z : Coeff d)
    (mag : FasterSVP.GDD26.norm (position B z) ≤ (2:ℝ)^b) :
    ∀ i, (z i).natAbs ≤ 2^digitBound m d s b := by
  let Y : Mat m 1 := fun r _ => position B z r
  have h := (Common.input B).mono ws
  have L : Common (C5.leftCoordinates B) (inverseWidth d (s+s+m)+s+d) := (h.transpose.mul h).inv.mul h.transpose
  have y := (C5.Widths.lattice_common B Y (fun _ => ⟨z,rfl⟩)
    (fun i _ => (C5.coord_le_norm (position B z) i).trans mag)).mono (Nat.add_le_add_right ws b)
  have eq : (C5.leftCoordinates B).mulVec (position B z) = fun i => (z i : ℚ) := by
    unfold position
    rw [Matrix.mulVec_mulVec,C5.coordinates_left B rk,Matrix.one_mulVec]
  intro i
  have en := (L.mul y).entry i 0
  have atWord : (C5.leftCoordinates B * Y) i 0 = (z i : ℚ) := congrFun eq i
  rw [atWord,Encoding.encRat_length,Rat.num_intCast,Rat.den_intCast] at en
  exact (Nat.size_le.mp (show (z i).natAbs.size ≤ digitBound m d s b by unfold digitBound; omega)).le

theorem coeff_of_norm {m d s b} (B : Mat m d) (rk : FullColRank B) (ws : width B ≤ s) (z : Coeff d)
    (mag : FasterSVP.GDD26.norm (position B z) ≤ (2:ℝ)^b) :
    zwidth z ≤ 1+d*(digitBound m d s b+2) :=
  C5.digits_width z le_rfl (digits_of_norm B rk ws z mag)

theorem facet_words {m d} (B : Mat m d) (rk : FullColRank B) (z : Coeff d) (rel : Relevant B z) :
    zwidth z ≤ 1+d*(digitBound m d (width B) (3*width B)+2) :=
  coeff_of_norm B rk le_rfl z (C5.facet_norm B le_rfl z rel)

theorem residual_words {m d s} (B : Mat m d) (t : Point m) (z : Coeff d)
    (wb : width B ≤ s) (wt : pwidth t ≤ s) (wz : zwidth z ≤ s) :
    pwidth (t+position B z) ≤ MV.scoreWidth m d s := by
  have one (i : Fin m) := MV.residual_word B z t i wb wz wt
  have pair (i : Fin m) : ((t+position B z) i).num.natAbs.size + ((t+position B z) i).den.size + 1 ≤ 2*MV.residualWidth d s+1 := by
    have num := (one i).num
    have den := (one i).den
    change (t i+position B z i).num.natAbs.size ≤ _ at num
    change (t i+position B z i).den.size ≤ _ at den
    change (t i+position B z i).num.natAbs.size+(t i+position B z i).den.size+1 ≤ _
    omega
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pair i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at total
  exact Nat.add_le_add_left total 1

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.ModelWidths
