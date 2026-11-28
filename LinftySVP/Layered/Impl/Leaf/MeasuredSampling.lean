import LinftySVP.Layered.Impl.Leaf.MeasuredDraw
import LinftySVP.Layered.Impl.Leaf.Rank
import LinftySVP.Layered.Impl.Leaf.MeasuredInverse

/-! The exact physical rank and retention draws each fit a small part of
the leaf overhead. These estimates count bounded rejection instructions. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.MeasuredSampling

open Algorithm Model Parameters ReduceBasis Pilot
open private MeasuredDraw.depth_words from LinftySVP.Layered.Impl.Leaf.MeasuredDraw
open private MeasuredInverse.power_succ_mul from LinftySVP.Layered.Impl.Leaf.MeasuredInverse

private theorem paired_power (A B X i j : ℕ) :
    (A*X^i)*(B*X^j) = (A*B)*X^(i+j) := by
  rw [pow_add]
  ac_rfl

def bitsBound (a : Input) := 10^30*a.X^95

theorem rankBits {r a d c} (node : NodeAt r a d 0 c) :
    bits (proposalModulus d : ℤ) ≤ bitsBound a := by
  let X := a.X
  let D := MeasuredInput.amount a
  let W := MeasuredDraw.depthBits a
  have hp := MeasuredInput.bound a
  have X69 := Nat.pow_le_pow_right a.positive (show 6 ≤ 94 by decide)
  have one := Nat.one_le_pow 94 X a.positive
  have hv : W ≤ 10^7*X^94 := Nat.mul_le_mul_left _ X69
  have k : 8*(D+W)+3 ≤ 10^29*X^94 := by
    change D ≤ 10^28*X^94 at hp
    norm_num1 at hv hp ⊢ 
    omega
  have n : a.n ≤ X := by unfold X Input.X; omega
  have op := Nat.mul_le_mul n k
  rw [MeasuredInverse.power_succ_mul] at op
  change _ ≤ 10^29*X^95 at op
  have h : bits (proposalModulus d : ℤ) ≤ a.n*(8*(D+W)+3)+1 :=
    MeasuredDraw.proposal_width node
  have px := Nat.one_le_pow 95 X a.positive
  change bits (proposalModulus d : ℤ) ≤ 10^30*X^95
  norm_num1 at op ⊢
  omega

theorem retentionWidth {r a d c} (node : NodeAt r a d 0 c) :
    Rational.Width (Leaf.retention d) (bitsBound a) := by
  let n := a.n
  let X := a.X
  let B := MeasuredDraw.depthBits a
  let j := treeDepth n
  have size := MeasuredDraw.depth_words a
  have ho := size.1
  have hp := size.2.2.1
  have original : bits ((widthNum n j ^ n : ℕ) : ℤ) ≤ n*B+1 :=
    (Implementation.addressBits_pow_le _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ho) 1)
  have padded : bits ((paddedNum n j ^ n : ℕ) : ℤ) ≤ n*B+1 :=
    (Implementation.addressBits_pow_le _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hp) 1)
  have cap : bits (⌈proposals d⌉₊ : ℤ) ≤ B := by
    apply (cast_bits_le (count_lt_listCap node).le).trans
    exact Implementation.ClosureThreshold.Lmax_width a.n a.S
  have num₀ : bits ((N n*paddedNum n j^n : ℕ) : ℤ) ≤ B+(n*B+1) := by
    rw [Nat.cast_mul]
    exact (Random.bits_mul_le ..).trans (Nat.add_le_add size.2.2.2 padded)
  have den₀ : bits ((widthNum n j^n*⌈proposals d⌉₊ : ℕ) : ℤ) ≤ (n*B+1)+B := by
    rw [Nat.cast_mul]
    exact (Random.bits_mul_le ..).trans (Nat.add_le_add original cap)
  have nn : n ≤ X := by unfold n X Input.X; omega
  have p : n*B ≤ 10^7*X^7 := by
    have u := Nat.mul_le_mul_right B nn
    change _ ≤ X*(10^7*X^6) at u
    rw [MeasuredInverse.power_succ_mul] at u
    exact u
  have g : B ≤ 10^7*X^95 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right a.positive (by decide : 6 ≤ 95))
  have f : n*B ≤ 10^7*X^95 := p.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right a.positive (by decide : 7 ≤ 95)))
  have one := Nat.one_le_pow 95 X a.positive
  have total : B+(n*B+1) ≤ bitsBound a := by change _ ≤ 10^30*X^95; norm_num1 at f g ⊢; omega
  have pD := den₀.trans ((Nat.add_comm (n*B+1) B).le.trans total)
  rw [retention_ratio d a.valid.1 (mesh_positive node).1]
  rw [← Int.cast_natCast,← Int.cast_natCast]
  have positive : 1 ≤ bitsBound a :=
    one.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < (10:ℕ)^30))
  exact Budgets.quotient positive (num₀.trans total) pD

private theorem tariff (a : Input) (m : ℕ) (width : bits (m : ℤ) ≤ bitsBound a) :
    64*(16+CoordinateDraw.ops m (attempts a.n a.S)+9) ≤ overhead a.n a.S := by
  let X := a.X
  have R : attempts a.n a.S ≤ 10^7*X^6 := Implementation.ClosureThreshold.attempts_value a.n a.S
  have K : Nat.clog 2 m ≤ bitsBound a :=
    Nat.clog_le_of_le_pow (Nat.size_le.mp width).le
  have one := Nat.one_le_pow 95 X a.positive
  have K' : Nat.clog 2 m+1 ≤ 10^31*X^95 := by
    change Nat.clog 2 m ≤ 10^30*X^95 at K
    norm_num1 at K ⊢
    omega
  have prod := Nat.mul_le_mul R K'
  rw [paired_power, ← pow_add] at prod
  change _ ≤ 10^38*X^101 at prod
  have p := Nat.mul_le_mul_left (10^38) (Nat.pow_le_pow_right a.positive (by decide : 101 ≤ 128))
  have unit := Nat.one_le_pow 128 X a.positive
  have h : attempts a.n a.S*(Nat.clog 2 m+1) ≤ 10^38*X^128 := prod.trans p
  change 64*(16+(29*attempts a.n a.S*(Nat.clog 2 m+1)+18)+9) ≤ 10^60*X^128
  rw [Nat.mul_assoc 29]
  norm_num1 at h ⊢
  omega

theorem rank_fee {r a d c} (node : NodeAt r a d 0 c) :
    64*(16+CoordinateDraw.ops (proposalModulus d) (attempts a.n a.S)+9) ≤ overhead a.n a.S :=
  tariff a _ (rankBits node)

theorem coin_fee {r a d c} (node : NodeAt r a d 0 c) :
    64*(16+CoordinateDraw.ops (Leaf.retention d).den (attempts a.n a.S)+9) ≤ overhead a.n a.S :=
  tariff a _ (retentionWidth node).den

end LinftySVP.Layered.Main.Impl.Leaf.MeasuredSampling
