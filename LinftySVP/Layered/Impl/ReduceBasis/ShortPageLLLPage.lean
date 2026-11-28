import LinftySVP.Layered.Impl.ReduceBasis.ShortPageLLLVisit
import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLBill

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open FasterSVP.GDD26 Preprocessing C5.Widths

theorem lll_work_word {m d} (a : Input) (B : Mat m d) (rank : FullColRank B)
    (wb : width B ≤ (scale a)^1536) : ((lll B).work+1).size ≤ stdWidth a := by
  let x := scale a
  let b := 160+x*(1536*224)
  have hx : 2 ≤ x := two a
  have cost := C5.lll_bits_work_explicit B rank
  have cap : (lll B).work ≤ 51216629475208522332170872770886202304171*(width B)^224 := by omega
  have wide : (lll B).work ≤ 2^b := cap.trans (by
    calc
      _ ≤ 2^160*((2^x)^1536)^224 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (wb.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)) _)
      _ = _ := by rw [show b=160+(x*1536)*224 by dsimp only [b]; omega,pow_add,pow_mul 2 (x*1536) 224,pow_mul 2 x 1536])
  have size : ((lll B).work+1).size ≤ b+2 := by
    apply Nat.size_le.mpr
    rw [show b+2=(b+1)+1 by omega,pow_succ,pow_succ]
    have pos : 0<2^b := by positivity
    omega
  have bits : b+2 ≤ x^40 := by
    dsimp [b]; change 160+x*344064+2 ≤ x^40
    c5_matrix_bound hx
  exact size.trans (C5.Widths.std bits (by decide))

private theorem transform_limit {m d x e t b s : ℕ} (hx : 2 ≤ x) (hm : m ≤ x) (hd : d ≤ x)
    (wt : t ≤ x^e) (wb : b ≤ x^(e+68)) (ws : s ≤ x^(2*(e+68)+44)) :
    6*(SlideGramSize.inverseWidth d (t+t+m)+t+d+b+m)+3+s ≤ x^(2*(e+68)+60) := by
  unfold SlideGramSize.inverseWidth
  c5_matrix_bound hx

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
