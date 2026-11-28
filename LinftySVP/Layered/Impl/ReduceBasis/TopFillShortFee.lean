import LinftySVP.Layered.Impl.ReduceBasis.TopFillHistory
import LinftySVP.Layered.Impl.ReduceBasis.TopDischarge

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 Kern SlideVolume

/-- Only the fixed parent instructions, excluding the child's model work. -/
def fillShortExtra {m d} (B : Mat m d) :=
  fillHistoryFee B+childLayoutFee m d+97+(9+(2+(d*(4+6)+3)))

theorem fillGramFeeBound (x : ℕ) (hx : 1≤x) :
    gramSteps x x (1024*x^2)≤400000*x^6 := by
  have p0 : 1≤x^6 := Nat.one_le_pow _ _ hx
  have p1 : x≤x^6 := by simpa using Nat.pow_le_pow_right hx (show 1≤6 by decide)
  have p2 : x^2≤x^6 := Nat.pow_le_pow_right hx (by decide)
  have p3 : x^3≤x^6 := Nat.pow_le_pow_right hx (by decide)
  have p4 : x^4≤x^6 := Nat.pow_le_pow_right hx (by decide)
  have p5 : x^5≤x^6 := Nat.pow_le_pow_right hx (by decide)
  unfold gramSteps columnSteps projSteps coefSteps axpySteps dotSteps binSteps Kern.loopSteps
  nlinarith only [p0,p1,p2,p3,p4,p5]

/-- The complete measure, layout, 97 frame instructions and vector copy fit
one extra. The child's work is not used a second time. -/
theorem fillShortExtra_le {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) (hd : 64≤d) :
    fillShortExtra B≤SlideOracleV2.extra B := by
  let x := C5.width B+2
  have hx : 1≤x := by dsimp [x]; omega
  have hm : m≤x := by dsimp [x,C5.width]; omega
  have dn : d≤x := by dsimp [x,C5.width]; omega
  have ww : C5.width B≤x := by dsimp [x]; omega
  have vol : volumeWidth B≤6*x^2 := by
    unfold volumeWidth
    have mul := Nat.mul_le_mul_left (6*C5.width B) dn
    dsimp [x] at *; nlinarith
  have num : bits (prefixVolume (denominator B) B (d-blockLength d)).num≤6*x^2 :=
    (prefixWidth B ad.independent (Nat.sub_le ..)).num.trans vol
  have gram : gramSteps m d (SlideGramSize.gramWidth B)≤400000*x^6 := by
    apply le_trans _ (fillGramFeeBound x hx)
    unfold gramSteps columnSteps projSteps coefSteps axpySteps dotSteps binSteps Kern.loopSteps SlideGramSize.gramWidth
    change _ ≤ _
    gcongr
  have p0 : 1≤x^6 := Nat.one_le_pow _ _ hx
  have p1 : x≤x^6 := by simpa using Nat.pow_le_pow_right hx (show 1≤6 by decide)
  have p2 : x^2≤x^6 := Nat.pow_le_pow_right hx (by decide)
  have p3 : x^3≤x^6 := Nat.pow_le_pow_right hx (by decide)
  have md : m*d≤x^2 := by simpa [pow_two] using Nat.mul_le_mul hm dn
  have rest : fillShortExtra B≤1000000*x^6 := by
    unfold fillShortExtra fillHistoryFee fillVolumeFee childLayoutFee copyCost arraySteps tailSteps
    unfold productSteps Kern.loopSteps denSteps
    have qd : d-blockLength d≤x := (Nat.sub_le ..).trans dn
    have product : (d-blockLength d)*(185+120*volumeWidth B)≤x*(185+120*(6*x^2)) := by gcongr
    nlinarith only [gram,num,md,hm,dn,p0,p1,p2,p3,product]
  have xl : 200≤x := by
    have cells := width_cells B
    have prod := Nat.mul_le_mul (show 64 ≤ m from hd.trans ad.columns_le_rows) hd
    dsimp [x]; nlinarith
  have coefficient : 1000000≤32*x^2 := by nlinarith
  have finish := Nat.mul_le_mul_right (x^6) coefficient
  rw [SlideOracleV2.extra_eq]
  change fillShortExtra B≤32*x^8
  calc _ ≤ 1000000*x^6 := rest
       _ ≤ (32*x^2)*x^6 := finish
       _ = _ := by ring

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
