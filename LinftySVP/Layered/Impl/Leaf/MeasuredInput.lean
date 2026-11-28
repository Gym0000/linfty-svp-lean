import LinftySVP.Layered.Impl.Merge.MeasuredWidth
import LinftySVP.Layered.Impl.ReduceBasis.Rational
import LinftySVP.Layered.Proofs.NodeWords

/-! Measured widths at the leaf node use the actual lattice denominator and
scale. The larger frozen payload envelope certifies arbitrary encoded words
in the wire ABI. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.MeasuredInput

open Algorithm Model Preprocessing FasterSVP.GDD26 ReduceBasis
open private Merge.MeasuredWidth.denominator Merge.MeasuredWidth.coordinate
  from LinftySVP.Layered.Impl.Merge.MeasuredWidth
open private listDen listDen_pos from LinftySVP.Layered.Proofs.ListWordsBound
open private magExp mesh_den_eq from LinftySVP.Layered.Proofs.ListWords
open private node_ctx cell_abs from LinftySVP.Layered.Proofs.NodeWords

def amount (a : Input) := Merge.MeasuredWidth.amount a+12*a.n+18

private theorem monotone {q : ℚ} {B L : ℕ} (h : Merge.Coordinates.Width q B) (fit : B ≤ L) :
    Rational.Width q L := ⟨h.num.trans fit,h.den.trans fit⟩

theorem bound (a : Input) : amount a ≤ 10^28*a.X^94 := by
  have h := Merge.MeasuredWidth.polynomial a
  have n : a.n ≤ a.X := by unfold Input.X; omega
  have X := Nat.le_self_pow (by decide : 94 ≠ 0) a.X
  have one := Nat.one_le_pow 94 a.X a.positive
  unfold amount
  norm_num1 at h ⊢
  omega

theorem centers {a : Input} {r d k c} (spec : ReductionSpec r) (node : NodeAt r a d k c) :
    ∀ i, Rational.Width (c i) (amount a) := by
  obtain ⟨ell,g,A,md,v,scale,gamma,eq,sel,valid,hpos,pass,hmesh,p,hd,hc⟩ := node_ctx r a node
  have size := Merge.MeasuredWidth.denominator spec node
  have det := A4Math.det_ne_zero_of_sameLattice (sel ▸ (spec g.basis valid).1) valid.2
  intro i
  have div : (c i).den ∣ listDen d := by
    have er : listDen d = md*denLcm A := by
      rw [eq]
      change (mesh a.B g.p ell).den*denLcm A = _
      rw [mesh_den_eq a g.p ell hpos,hmesh]
      rfl
    exact er.symm ▸ hc i
  have val := cell_abs a A ell scale pass det v c p i
  refine monotone (Merge.MeasuredWidth.coordinate (c i) (listDen_pos d) div val) ?_
  unfold amount Merge.MeasuredWidth.amount magExp
  omega

theorem basis {a : Input} {r d k c} (spec : ReductionSpec r) (node : NodeAt r a d k c) :
    ∀ i j, Rational.Width (d.gamma.basis i j) (amount a) := by
  obtain ⟨ell,g,A,md,v,scale,gamma,eq,sel,valid,hpos,pass,hmesh,p,hd,hc⟩ := node_ctx r a node
  have same : SameLattice A g.basis := sel ▸ (spec g.basis valid).1
  obtain ⟨D,pos,sz,div⟩ := C5.reachable_denominator a ell scale g gamma
  intro i j
  have denom : (A i j).den ∣ D :=
    (entry_den_dvd_of_mem_lattice g.basis (same ▸ A4Math.col_mem_lattice A j) i).trans div
  have wide := C5.radius_magnitude a ell scale A pass i j
  rw [eq]
  apply monotone (Merge.MeasuredWidth.coordinate (A i j) pos denom wide)
  unfold amount Merge.MeasuredWidth.amount magExp
  omega

end LinftySVP.Layered.Main.Impl.Leaf.MeasuredInput
