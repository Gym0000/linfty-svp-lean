import LinftySVP.Layered.Impl.Leaf.MeasuredInput
import LinftySVP.Layered.Impl.Leaf.Budgets

/-! The sampling modulus and retention rate have measured bit bounds from
the actual scale and mesh. These widths do not use the padded wire envelope. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.MeasuredDraw

open Algorithm Model ReduceBasis Parameters
open private meshDen mesh_eq_inv meshDen_bits meshDen_pos' magExp from LinftySVP.Layered.Proofs.ListWords
open private node_ctx from LinftySVP.Layered.Proofs.ListWords

private theorem rat_bits {q : ℚ} (K : ℕ) (h : (FasterSVP.GDD26.encRat q).length ≤ K) : Rational.Width q K := by
  rw [Preprocessing.Encoding.encRat_length] at h
  exact ⟨by change q.num.natAbs.size ≤ _; omega,by change q.den.size ≤ _; omega⟩

theorem scalars {r a d c k} (node : NodeAt r a d k c) :
    Rational.Width d.ell (MeasuredInput.amount a) ∧ Rational.Width d.delta (MeasuredInput.amount a) := by
  obtain ⟨ell,g,A,md,v,scale,gamma,eq,sel,valid,pos,pass,hmesh,co,div,cs⟩ := node_ctx r a node
  have a1 : candidateEncodingBound a.B ≤ MeasuredInput.amount a := by
    unfold MeasuredInput.amount Merge.MeasuredWidth.amount magExp
    omega
  have em := scaleGrid_encoding_polynomial a.B a.valid.1 ell scale
  rw [eq]
  have prime : PrimeAt a ell g.p := by
    obtain ⟨p,h,ret⟩ := gamma
    rwa [gamma_prime_tag ret]
  have mdBound : bits (meshDen a g.p ell : ℤ) ≤ meshBits a := meshDen_bits a g.p ell scale prime pos
  have one : 1 ≤ MeasuredInput.amount a := by unfold MeasuredInput.amount; omega
  refine ⟨rat_bits _ (em.trans a1),?_⟩
  change Rational.Width (mesh a.B g.p ell) _
  rw [mesh_eq_inv]
  have W : Rational.Width (((1:ℤ) : ℚ)/((meshDen a g.p ell : ℤ) : ℚ)) (MeasuredInput.amount a) := by
    exact Budgets.quotient one (by change 1 ≤ _; exact one)
      (mdBound.trans (by unfold MeasuredInput.amount Merge.MeasuredWidth.amount; omega))
  simpa only [Int.cast_one,Int.cast_natCast,one_div] using W

def depthBits (a : Input) := 10^7*a.X^6

private theorem depth_words (a : Input) :
    bits (widthNum a.n (treeDepth a.n) : ℤ) ≤ depthBits a ∧
    bits (widthDen a.n (treeDepth a.n) : ℤ) ≤ depthBits a ∧
    bits (paddedNum a.n (treeDepth a.n) : ℤ) ≤ depthBits a ∧ bits (N a.n : ℤ) ≤ depthBits a := by
  let n := a.n
  let X := a.X
  let j := treeDepth n
  have one : 1 ≤ X^6 := Nat.one_le_pow 6 X a.positive
  have dim : n+1 ≤ X := by unfold n X Input.X; omega
  have left : n ≤ X^6 := (Nat.le_succ n).trans (dim.trans (Nat.le_self_pow (by decide) _))
  have wd₁ : (n^3+1).size ≤ 3*n+3 := by
    have h := Implementation.addressBits_pow_le n 3
    have u := Implementation.MatrixParsing.addressBits_add_le (n^3) 1
    change (n^3).size ≤ 3*n.size+1 at h
    change (n^3+1).size ≤ (n^3).size+1+1 at u
    have s : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have wd₂ : (n^3).size ≤ 3*n+1 := by
    have h : (n^3).size ≤ 3*n.size+1 := Implementation.addressBits_pow_le n 3
    have le : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have le : j ≤ 304*X^6 := by
    exact (treeDepth_eq n).le.trans ((computedDepth_le_searchBound n).trans
      (Nat.mul_le_mul_left 304 (Nat.pow_le_pow_left dim 6)))
  have WN := Implementation.addressBits_mul_le (n^3+1) (20^j)
  have WD := Implementation.addressBits_mul_le (n^3) (19^j)
  have F : (20^j : ℕ).size ≤ j*5+1 := Implementation.addressBits_pow_le 20 j
  have G : (19^j : ℕ).size ≤ j*5+1 := Implementation.addressBits_pow_le 19 j
  have Fn : bits (widthNum n j : ℤ) ≤ 1600*X^6 := by
    change ((n^3+1)*20^j).size ≤ _
    change ((n^3+1)*20^j).size ≤ (n^3+1).size+(20^j).size at WN
    omega
  have Gn : bits (widthDen n j : ℤ) ≤ 1600*X^6 := by
    change (n^3*19^j).size ≤ _
    change (n^3*19^j).size ≤ (n^3).size+(19^j).size at WD
    omega
  have unit : (n+1).size ≤ X^6 := (Nat.size_le.mpr Nat.lt_two_pow_self).trans
    (dim.trans (Nat.le_self_pow (by decide) _))
  have pad := Implementation.addressBits_mul_le (8*n^3) (n+1)
  have pad0 : (8*n^3).size ≤ 4+(n^3).size := Implementation.addressBits_mul_le 8 (n^3)
  change ((8*n^3)*(n+1)).size ≤ (8*n^3).size+(n+1).size at pad
  have pd : (padding n).size ≤ 10*X^6 := by unfold padding; omega
  have pd' : (widthDen n j).size ≤ 1600*X^6 := Gn
  have fn' : (widthNum n j).size ≤ 1600*X^6 := Fn
  have h₀ : (padding n*widthDen n j).size ≤ (padding n).size+(widthDen n j).size :=
    Implementation.addressBits_mul_le (padding n) (widthDen n j)
  have h₁ : (widthNum n j+padding n*widthDen n j).size ≤ (widthNum n j).size+(padding n*widthDen n j).size+1 :=
    Implementation.MatrixParsing.addressBits_add_le (widthNum n j) (padding n*widthDen n j)
  have P : bits (paddedNum n j : ℤ) ≤ 3300*X^6 := by
    change (widthNum n j+padding n*widthDen n j).size ≤ _
    omega
  refine ⟨Fn.trans ?_,Gn.trans ?_,P.trans ?_,?_⟩
  · change _ ≤ 10000000*X^6; omega
  · change _ ≤ 10000000*X^6; omega
  · change _ ≤ 10000000*X^6; omega
  · exact Implementation.ClosureThreshold.N_width a.n a.S

theorem proposal_width {r a d c} (node : NodeAt r a d 0 c) :
    bits (proposalModulus d : ℤ) ≤ a.n*(8*(MeasuredInput.amount a+depthBits a)+3)+1 := by
  let T := MeasuredInput.amount a+depthBits a
  have sz := scalars node
  have clean := depth_words a
  have wp : bits (halfNum d) ≤ 3*T := by
    have a0 := (Random.bits_mul_le d.ell.num (paddedNum a.n (treeDepth a.n) : ℤ))
    have a1 := (Random.bits_mul_le (d.ell.num*(paddedNum a.n (treeDepth a.n) : ℤ)) (d.delta.den : ℤ))
    have z := sz.1.num
    have y := clean.2.2.1
    have x := sz.2.den
    unfold halfNum T
    omega
  have dn := halfDen_pos d a.valid.1 (mesh_positive node).2
  have wabs (p : ℤ) : bits (-p) = bits p := by simp [bits,FasterSVP.RAM.bits]
  have h : bits (halfSide d) ≤ 3*T := by
    unfold halfSide
    rw [half_ratio d a.valid.1 (mesh_positive node).2,ceil_of_ratio _ _ dn,wabs]
    exact (Implementation.bits_ediv_le _ _).trans ((wabs _).symm ▸ wp)
  have v : bits (2*halfSide d) ≤ 8*T+3 :=
    (Random.bits_mul_le ..).trans (by have one : bits (2:ℤ) = 2 := rfl; omega)
  have x := (cast_bits_le (show (2*halfSide d).toNat ≤ (2*halfSide d).natAbs by omega)).trans v
  unfold proposalModulus
  exact (Implementation.addressBits_pow_le ..).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ x) 1)

end LinftySVP.Layered.Main.Impl.Leaf.MeasuredDraw
