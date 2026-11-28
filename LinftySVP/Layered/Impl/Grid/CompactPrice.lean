import LinftySVP.Layered.Impl.Grid.Compact
import LinftySVP.Layered.Impl.Grid.PointerOps

/-! The compact run and the per-instruction relocation charge fit two
ordinary window units, independently of heap and caller code addresses. -/
namespace LinftySVP.Layered.Main.Impl.Grid.Compact
open Algorithm Structured Kit Model
open private Candidate.IntegerPreimage.buildFee Candidate.IntegerPreimage.adjustFee from LinftySVP.Layered.Impl.Candidate
open private InputLength.lengths from LinftySVP.Layered.Impl.Grid.InputLength

private theorem polynomial (n : ℕ) : MatrixCore.fuel n ≤ 1000*(n+2)^4 := by
  have sub := Nat.mul_le_mul_right (Candidate.IntegerPreimage.adjustFee n+3) (Nat.sub_le n 1)
  let upper := 18+(19*(n*n)+11+(3*GramRun.matrixSteps n+(n*n*14+14+n*(Candidate.IntegerPreimage.adjustFee n+3))+1+5))
  have le : MatrixCore.fuel n ≤ upper := by
    unfold MatrixCore.fuel GramRun.steps Candidate.IntegerPreimage.buildFee upper
    rw [show Machine.layout.length=18 from rfl]
    omega
  apply le.trans
  unfold upper GramRun.matrixSteps Candidate.IntegerPreimage.adjustFee
  ring_nf
  omega

theorem fuel_le (a : Input) : MatrixCore.fuel a.n ≤ Gamma.Preparation.scale a := by
  have p := (Nat.pow_le_pow_left (show a.n+2 ≤ a.n+a.S+2 by omega) 4).trans
    (Nat.pow_le_pow_right (show 0 < a.n+a.S+2 by omega) (by decide : 4 ≤ 256))
  have mul := Nat.mul_le_mul (by decide : 1000 ≤ 10^20) p
  have fuel := polynomial a.n
  unfold Gamma.Preparation.scale payloadBits
  omega

private theorem count {r a} (j : Call r a) : j.payload.length ≤ 10+4*(a.n*a.n)+a.n := by
  have basis (A : RationalBasis a.n) : (wordsB A).length=1+2*a.n*a.n := by
    change (a.n :: (Gamma.InputSize.fractionWords A) : List ℤ).length=_
    simp [Gamma.InputSize.fraction_length,Nat.add_comm]
  unfold Call.payload Layout.payload
  cases e : j.mode <;> simp [gammaWords,basis,Layout.suffix,wordsQ,Nat.mul_assoc] <;> omega

private theorem compact_unit {r a} (j : Call r a) : (window j).unit 302 ≤ 13*(Gamma.Preparation.scale a)^4 := by
  let X := Gamma.Preparation.scale a
  have x : 316 ≤ X := by
    have p : 1 ≤ (a.n+a.S+2)^256 := Nat.one_le_pow _ _ (by omega)
    change 316 ≤ a.n+a.S+payloadBits a+2
    unfold payloadBits
    omega
  have S : a.S ≤ X := by unfold X Gamma.Preparation.scale; omega
  have lim := InputLength.lengths a
  have cnt := count j
  have top : (window j).hi ≤ 316*X := by
    change 258+j.payload.length+1+4*(a.n*a.n)+5*a.n ≤ _
    omega
  have high : max (window j).hi 302 ≤ X^2 := by
    rw [pow_two]; apply max_le
    · exact top.trans (Nat.mul_le_mul_right X x)
    · nlinarith
  have A : addressBits (max (window j).hi 302) ≤ X^2 :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans high
  have ww : (window j).width ≤ X^2+2 := Nat.add_le_add_right (Bounds.budget_fits a) 2
  have env : ((window j).env 302).width+1 ≤ 3*X^2 := by
    change (window j).width+addressBits _+2+1 ≤ _
    have : 5 ≤ X^2 := by nlinarith
    omega
  have square := Nat.pow_le_pow_left env 2
  have order := Nat.pow_le_pow_right (show 1 ≤ X by omega) (by decide : 2 ≤ 4)
  have one := Nat.one_le_pow 4 _ (show 1 ≤ X by omega)
  change 1+3*addressBits _+(((window j).env 302).width+1)^2 ≤ 13*X^4
  rw [show (3*X^2)^2=9*X^4 by ring] at square
  omega

theorem paid {r a} (j : Call r a) (w : Window) (L pc k k' : ℕ) (ww : stdWidth a ≤ w.width)
    (room : w.ptr ≤ w.hi) (code : pc ≤ L) (low : k ≤ MatrixCore.fuel a.n) (high : k' ≤ MatrixCore.fuel a.n) :
    (window j).unit 302*k+(k+k')*PointerTypes.overhead (shift w) pc ≤ 2*w.unit L := by
  let X := Gamma.Preparation.scale a
  let A := addressBits (max w.hi L)
  let W := (w.env L).width
  have x : 1 ≤ X := by have := Gamma.Preparation.scale_ge a; omega
  have g := fuel_le a
  have big : k' ≤ X := high.trans g
  have wd : 100*X^6 ≤ w.width := ww
  have minor : (window j).unit 302*k ≤ w.width := by
    have u := Nat.mul_le_mul (compact_unit j) (low.trans g)
    change _ ≤ 13*X^4*X at u
    have order := Nat.pow_le_pow_right x (by decide : 5 ≤ 6)
    rw [show 13*X^4*X=13*X^5 by ring] at u
    omega
  have addrs : (shift w).size ≤ A := Nat.size_le_size (show shift w ≤ max w.hi L from
    (Nat.sub_le _ _).trans (room.trans (Nat.le_max_left ..)))
  have pcs : pc.size ≤ A := Nat.size_le_size (code.trans (Nat.le_max_right ..))
  have extra : PointerTypes.overhead (shift w) pc ≤ 4*(A+1) := by unfold PointerTypes.overhead; omega
  have count : 4*(k+k') ≤ w.width := by have := Nat.le_self_pow (by decide : 6 ≠ 0) X; omega
  have extraFee : (k+k')*PointerTypes.overhead (shift w) pc ≤ W^2 := by
    have mul := Nat.mul_le_mul_left (k+k') extra
    rw [show (k+k')*(4*(A+1))=(4*(k+k'))*(A+1) by ring] at mul
    apply mul.trans
    rw [pow_two]
    have env : W=w.width+A+2 := rfl
    exact Nat.mul_le_mul (by omega) (by omega)
  have self : w.width ≤ W := by change w.width ≤ w.width+A+2; omega
  change _ ≤ 2*(1+3*A+(W+1)^2)
  nlinarith

end LinftySVP.Layered.Main.Impl.Grid.Compact
