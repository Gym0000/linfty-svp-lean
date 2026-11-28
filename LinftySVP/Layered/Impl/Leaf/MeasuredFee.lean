import LinftySVP.Layered.Impl.Leaf.MeasuredRun
import LinftySVP.Algorithm.TrustedPrimeHeightResources

/-! Charge initialization, each bounded iteration and the final copy
against the reserved fee of the returned leaf packet. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.MeasuredFee

open Algorithm Structured Model Parameters GeometryTariff
open private MeasuredInverse.power_succ_mul MeasuredInverse.cell_fee
  from LinftySVP.Layered.Impl.Leaf.MeasuredInverse

private theorem enlarge (a : Input) (C i j : ℕ) (h : i ≤ j) :
    C*a.X^i ≤ C*a.X^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right a.positive h)

private theorem dot {X n B C k : ℕ} (pos : 1 ≤ X) (dim : n ≤ X) (hb : B ≤ C*X^k) :
    Rows.dotBits n B ≤ (2*C+2)*X^(k+1) := by
  have h : n*(2*B+1) ≤ X*(2*(C*X^k)+1) := by gcongr
  conv at h => rhs; rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc 2 C,MeasuredInverse.power_succ_mul]
  rw [Nat.add_mul]
  have big := Nat.le_self_pow (show k+1 ≠ 0 by omega) X
  have one := Nat.one_le_pow (k+1) X pos
  unfold Rows.dotBits
  omega

private theorem basis_words (a : Input) :
    digitBits a ≤ 10^30*a.X^95 ∧ inverseBits a ≤ 10^34*a.X^97 ∧ forwardBits a ≤ 10^36*a.X^98 := by
  let X := a.X
  let n := a.n
  let T := MeasuredInverse.wordBudget a
  let B := digitBits a
  let I := inverseBits a
  let H := MeasuredInverse.determinantBits n T
  have dim : n ≤ X := by unfold n X Input.X; omega
  have t : T ≤ 10^28*X^94 := (min_le_right ..).trans (MeasuredInput.bound a)
  have fee := MeasuredInverse.cell_fee n X T a.positive dim t
  have below : H ≤ 10^32*X^97 := by
    unfold InverseTable.cellBound at fee
    omega
  have bb : B ≤ 10^30*X^95 := min_le_right ..
  have br : B ≤ 10^30*X^97 := bb.trans (enlarge a (10^30) 95 97 (by decide))
  have one := Nat.one_le_pow 97 X a.positive
  have ir : I ≤ 2*H+1+6*B+3 := min_le_right ..
  have ii : I ≤ 10^34*X^97 := by norm_num1 at below br ⊢; omega
  have df : Rows.dotBits n I ≤ (2*10^34+2)*X^98 := dot a.positive dim ii
  have ie : I ≤ 10^34*X^98 := ii.trans (enlarge a (10^34) 97 98 (by decide))
  refine ⟨bb,ii,?_⟩
  change I+Rows.dotBits n I ≤ 10^36*X^98
  norm_num1 at ie df ⊢
  omega

theorem geometry (a : Input) : 64*MeasuredProposal.geo a ≤ overhead a.n a.S := by
  let X := a.X
  let n := a.n
  let B := digitBits a
  let I := inverseBits a
  let F := forwardBits a
  have dim : n ≤ X := by unfold n X Input.X; omega
  obtain ⟨b,i,f⟩ := basis_words a
  have b' : B ≤ 10^30*X^99 := b.trans (enlarge a (10^30) 95 99 (by decide))
  have f' : F ≤ 10^36*X^99 := f.trans (enlarge a (10^36) 98 99 (by decide))
  have dotI : Rows.dotBits n I ≤ (2*10^34+2)*X^99 :=
    (dot a.positive dim i).trans (enlarge a (2*10^34+2) 98 99 (by decide))
  have dotF : Rows.dotBits n F ≤ (2*10^36+2)*X^99 := dot a.positive dim f
  have nn : n ≤ X^99 := dim.trans (Nat.le_self_pow (by decide) X)
  have e := Nat.one_le_pow 99 X a.positive
  have disp : Displacement.rowCost B+5 ≤ 10^40*X^99 := by
    unfold Displacement.rowCost
    norm_num1 at b' ⊢
    omega
  have inv : Rows.Mode.inverse.budget n I+5 ≤ 10^40*X^99 := by
    change 60+20*n+30*Rows.dotBits n I+5 ≤ _
    norm_num1 at dotI ⊢
    omega
  have fwd : Rows.Mode.forward.budget n F+5 ≤ 10^40*X^99 := by
    change 142+20*n+30*Rows.dotBits n F+60*(F+Rows.dotBits n F)+5 ≤ _
    norm_num1 at f' dotF ⊢
    omega
  have mul {q : ℕ} (hq : q ≤ 10^40*X^99) : n*q ≤ 10^40*X^128 := by
    have bound := Nat.mul_le_mul dim hq
    rw [MeasuredInverse.power_succ_mul] at bound
    exact bound.trans (enlarge a (10^40) 100 128 (by decide))
  have d1 := mul disp
  have d2 := mul inv
  have d3 := mul fwd
  have dn : n ≤ X^128 := dim.trans (Nat.le_self_pow (by decide) X)
  have unit := Nat.one_le_pow 128 X a.positive
  change 64*ProposalGeometry.cost n B I F ≤ 10^60*X^128
  unfold ProposalGeometry.cost Displacement.cost
  norm_num1 at d1 d2 d3 ⊢
  omega

private theorem scalars {r a d c} (node : NodeAt r a d 0 c) :
    16*(MeasuredStart.scalarFuel d+39) ≤ overhead a.n a.S := by
  let X := a.X
  have dim : a.n+1 ≤ X := by unfold X Input.X; omega
  have sz : a.S ≤ X := by unfold X Input.X; omega
  have lift (C k : ℕ) (h : k ≤ 128) : C*X^k ≤ C*X^128 := enlarge a C k 128 h
  have pos := a.positive
  have unit := Nat.one_le_pow 128 X pos
  have p1 := Nat.le_self_pow (by decide : 128 ≠ 0) X
  have p2 : a.n*a.n ≤ X^2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have nn : a.n*a.n ≤ X^128 := p2.trans (Nat.pow_le_pow_right pos (by decide))
  have nb : a.n.size ≤ a.n := Nat.size_le.mpr Nat.lt_two_pow_self
  have height : h a.n ≤ 100000*X^128 :=
    ((TrustedPrimeHeight.h_bound a.n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dim _))).trans
      (lift 100000 6 (by decide))
  have depth : computedDepth a.n ≤ 304*X^128 :=
    ((computedDepth_le_searchBound a.n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left dim _))).trans
      (lift 304 6 (by decide))
  have tree : treeDepth a.n ≤ 304*X^128 := (treeDepth_eq a.n).le.trans depth
  have hs : (8*h a.n).size ≤ 8*h a.n := Nat.size_le.mpr Nat.lt_two_pow_self
  have retry : Nat.clog 2 (Implementation.ClosureThreshold.calls a.n a.S) ≤ 10^7*X^128 := by
    have d : Nat.clog 2 (Implementation.ClosureThreshold.calls a.n a.S) ≤
        Implementation.ClosureThreshold.attempts a.n a.S := by
      rw [Implementation.ClosureThreshold.attempts_eq]
      omega
    have cost : Implementation.ClosureThreshold.attempts a.n a.S ≤ 10^7*X^6 :=
      Implementation.ClosureThreshold.attempts_value a.n a.S
    exact d.trans (cost.trans (lift (10^7) 6 (by decide)))
  have ws : MeasuredScalars.words a ≤ 10^28*X^128+10^7*X^128 :=
    (min_le_right ..).trans (Nat.add_le_add ((MeasuredInput.bound a).trans (lift (10^28) 94 (by decide)))
      (lift (10^7) 6 (by decide)))
  have wc : MeasuredCount.words a ≤ 10^9*X^128 := (min_le_right ..).trans (lift (10^9) 7 (by decide))
  have lg (m : ℕ) (h : bits (m : ℤ) ≤ MeasuredSampling.bitsBound a) : Nat.clog 2 m ≤ 10^30*X^128 := by
    have bound : Nat.clog 2 m ≤ 10^30*X^95 :=
      Nat.clog_le_of_le_pow (Nat.size_le.mp h).le
    exact bound.trans (lift (10^30) 95 (by decide))
  have modLog := lg _ (MeasuredSampling.rankBits node)
  have coinLog := lg _ (MeasuredSampling.retentionWidth node).den
  change 16*(MeasuredStart.scalarFuel d+39) ≤ 10^60*X^128
  unfold MeasuredStart.scalarFuel MeasuredScalars.fuel MeasuredCount.fuel Retry.stepBound Page.cost
  norm_num1 at retry ws wc modLog coinLog ⊢
  omega

theorem initialization {r a d c} (node : NodeAt r a d 0 c) (spec : ReductionSpec r)
    (words : (Request.leaf d c : Request a .leaf).widthOK) :
    8*(MeasuredStart.fuel d+1) ≤ overhead a.n a.S := by
  have x := MeasuredInverse.fee node spec words
  have y := scalars node
  unfold MeasuredStart.fuel
  omega

theorem cycle {r a d c} (node : NodeAt r a d 0 c) :
    8*(MeasuredRun.cycle d+3) ≤ overhead a.n a.S := by
  let X := a.X
  let n := a.n
  have rank := MeasuredSampling.rank_fee node
  have coin := MeasuredSampling.coin_fee node
  have geom := geometry a
  have call : LimitCall.invokeCost ≤ 1000 := by decide
  have np : n ≤ X^128 := (show n ≤ X by unfold n X Input.X; omega).trans (Nat.le_self_pow (by decide) X)
  have one := Nat.one_le_pow 128 X a.positive
  have next : 64*(100+Advance.bound a.n) ≤ overhead a.n a.S := by
    change 64*(100+(LimitCall.invokeCost+33+16*n)) ≤ 10^60*X^128
    norm_num1
    omega
  unfold MeasuredRun.cycle MeasuredProposal.fuel MeasuredProposal.transformFuel MeasuredProposal.branchFuel
    Selection.bound Stage.cost
  omega

private theorem final_fee (a : Input) : 8*(26+16*a.n) ≤ overhead a.n a.S := by
  let X := a.X
  have np : a.n ≤ X^128 := (show a.n ≤ X by unfold X Input.X; omega).trans (Nat.le_self_pow (by decide) X)
  have one := Nat.one_le_pow 128 X a.positive
  change 8*(26+16*a.n) ≤ 10^60*X^128
  norm_num1
  omega

private theorem count_two {r a d c} (node : NodeAt r a d 0 c) : 2 ≤ ⌈proposals d⌉₊ := by
  have he := (Leaf.mesh_positive node).1
  have radius : 0 < Leaf.radius d := LeafProposalBound.leaf_width_pos he _
  have extra : 0 ≤ fmax a.n d.ell := by rw [fmax_default]; positivity
  have ratio : (1 : ℚ) ≤ (Leaf.radius d+fmax a.n d.ell)/Leaf.radius d :=
    (le_div_iff₀ radius).mpr (by linarith)
  have count : N a.n ≤ ⌈proposals d⌉₊ := by
    have lo : (N a.n : ℚ) ≤ proposals d := by
      change (N a.n : ℚ) ≤ (N a.n : ℚ)*((Leaf.radius d+fmax a.n d.ell)/Leaf.radius d)^a.n
      have hp : 0 < (N a.n : ℚ) := by exact_mod_cast N_pos a.n
      exact le_mul_of_one_le_right hp.le (one_le_pow₀ ratio)
    exact_mod_cast lo.trans (Nat.le_ceil (proposals d))
  have hh : 1 ≤ 3*h a.n := by have h := h_ge_two a.n; omega
  have two : 2 ≤ 2^(3*h a.n) := Nat.pow_le_pow_right (show 1 ≤ (2:ℕ) by decide) hh
  exact (two.trans (Nat.le_mul_of_pos_right _ (k_pos a.n))).trans count

theorem fuel {r a d c} (node : NodeAt r a d 0 c) (spec : ReductionSpec r)
    (words : (Request.leaf d c : Request a .leaf).widthOK) :
    MeasuredRun.fuel d ≤ 3+(⌈proposals d⌉₊-1)*overhead a.n a.S := by
  let C := ⌈proposals d⌉₊
  let O := overhead a.n a.S
  have two : 2 ≤ C := count_two node
  have allowed : (1+2*C)*O ≤ (8*(C-1))*O := Nat.mul_le_mul_right O (by omega)
  have init : 8*(MeasuredStart.fuel d+1) ≤ O := initialization node spec words
  have tail := Nat.mul_le_mul_left C (final_fee a)
  have flat : 3+Returning.endBound d ≤ C*(26+16*a.n) := by
    change 3+(23+16*a.n*C) ≤ _
    rw [Nat.mul_add,Nat.mul_comm C (16*a.n)]
    have h : 26 ≤ C*26 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have total : MeasuredRun.fuel d ≤ MeasuredStart.fuel d+1+C*(MeasuredRun.cycle d+3)+C*(26+16*a.n) := by
    change MeasuredStart.fuel d+1+(C*(MeasuredRun.cycle d+3)+3+Returning.endBound d) ≤ _
    omega
  have all := Nat.mul_le_mul_left 8 total
  have cycleFee : 8*(C*(MeasuredRun.cycle d+3)) ≤ C*O := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left C (cycle node)
  have tailFee : 8*(C*(26+16*a.n)) ≤ C*O := by rw [Nat.mul_left_comm]; exact tail
  rw [Nat.mul_add 8, Nat.mul_add 8] at all
  have sum : 8*MeasuredRun.fuel d ≤ (1+2*C)*O := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  have bound := sum.trans allowed
  rw [Nat.mul_assoc] at bound
  change MeasuredRun.fuel d ≤ 3+(C-1)*O
  omega

end LinftySVP.Layered.Main.Impl.Leaf.MeasuredFee
