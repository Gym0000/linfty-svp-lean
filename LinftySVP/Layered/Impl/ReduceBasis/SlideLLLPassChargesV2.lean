import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLSizePassV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLScanFeeV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit ArrayKernel C5 SlideArrayCost LLL Preprocessing FasterSVP.GDD26
open private LLL.afterCopy from LinftySVP.Layered.Impl.ReduceBasis.LLLIteration

def iterationFee {m d} (B A : Mat m d) :=
  let C := reduceSuffix A 0
  Kern.sizeSteps m d (SlideSizeBounds.dataWidth A)+
    (tableFee d d (dotFee d (transformWidth B A))+
    (tableFee m d 16+(tableFee d d 16+(LLLCache.buildFee m d (SlideGramSize.gramWidth C)+(3+(37*(d-1)+8+2))))))

def passFee {m d} (B A : Mat m d) (U : Change d) :=
  widthFee A+(2+(iterationFee B A+(widthFee (reduceSuffix A 0)+(2+
    (widthFee (intMatrixRat (updated A U)).transpose+(1+12))))))

private theorem iterationPaid {p m d h} (hp : 257 < p) (bg : Store) (s : Static p m d h)
    (cache : LLLCache.Static p m d (cacheBase p m d) h)
    (B A : Mat m d) (U : Change d) (full : FullColRank B) (eqA : A=C5.applyChange B U)
    (af : FullColRank A) (pos : NaturalHeaders h) (fc : Gram.Free Gram.cols h) (fp : Gram.Free Gram.prior h) (fr : Gram.Free Gram.rows h) :
    let l := layout p m d hp bg
    let C := reduceSuffix A 0
    Within iteration (l.store h (initialData A U).grid)
      (l.store (Function.update h 29 (some (LLLCache.tagValue C : ℤ))) (reducedData A U).grid) (iterationFee B A) := by
  intro l C
  let a := sizedData A U
  let V := updated A U
  let v (i j : Fin d) := some (V i j : ℚ)
  let b := {a with v := v}
  let c := {b with gram := {b.gram with basis := C}}
  let e := {c with u := v}
  have size := sizePassPaid hp bg s A U af pos fc fp fr
  obtain ⟨uw,rw'⟩ := transformWidths B A U full eqA af
  have mul := transformPaid (hp := hp) (bg := bg) s a U (sizeReductionChange A 0) (fun _ _ => rfl)
    (by intro i j; simp [a,sizedData,SizePass.stage]) (transformWidth B A) uw rw' fc fr
  have basis := copyBasisPaid (hp := hp) (bg := bg) s b C
    (by intro i j; simp [b,a,sizedData,SizePass.stage,C]) fc fr
  have current := copyUPaid (hp := hp) (bg := bg) s c V (fun _ _ => rfl) fc fr
  have rep : e.gram=Gram.stage C d := LLL.afterCopy A
  have cf : FullColRank C := fullColRank_mul_intMatrix A af _ (sizeReductionChange_isUnit A 0)
  have hit := choosePaid hp bg cache C (SlideGramSize.gramOperands C cf) e rep fc.1 fp
  have final : e=reducedData A U := by
    change ⟨e.gram,e.tables,e.u,e.v⟩=reducedData A U
    rw [rep]; rfl
  rw [← final]
  exact size.seq (mul.seq (basis.seq (current.seq hit)))

set_option maxHeartbeats 1200000 in
theorem passPaid {p m d} (hp : 257 < p) (bg : Store) (B A : Mat m d) (U : Change d)
    (full : FullColRank B) (eqA : A=C5.applyChange B U) (af : FullColRank A) (n ops peak : ℕ) :
    let l := layout p m d hp bg
    let w₀ := C5.width B
    let C := reduceSuffix A 0
    let w := chargeWidth B A C (updated A U)
    let h := active p m d n ops peak w₀
    let h' := tagged (active p m d n (ops+arithmeticFee w) (max peak w) w₀) (LLLCache.tagValue C)
    Within chargedIteration (l.store h (initialData A U).grid) (l.store h' (reducedData A U).grid) (passFee B A U) := by
  intro l wb C w h out
  let wa := C5.width A
  let wc := C5.width C
  let V := updated A U
  let wv := C5.width (intMatrixRat V)
  let tag := LLLCache.tagValue C
  let a := initialData A U
  let b := reducedData A U
  let h₁ := Function.update h (50 : Port) (some (wa : ℤ))
  let h₂ := Function.update h₁ (60 : Port) (some (wa : ℤ))
  let h₃ := tagged h₂ tag
  let h₄ := Function.update h₃ (50 : Port) (some (wc : ℤ))
  let subtotal := (wa : ℤ)+wc+wb
  let h₅ := Function.update h₄ (60 : Port) (some subtotal)
  let h₆ := Function.update h₅ (50 : Port) (some (wv : ℤ))
  let h₇ := Function.update h₆ (60 : Port) (some (w : ℤ))
  have sw := activeShape p m d n ops peak wb
  have s₂ := (sw.set 50 (by simp [ShapeSlot]) (wa : ℤ)).set 60 (by simp [ShapeSlot]) (wa : ℤ)
  have s₃ := s₂.set 29 (by simp [ShapeSlot]) (tag : ℤ)
  have s₅ := (s₃.set 50 (by simp [ShapeSlot]) (wc : ℤ)).set 60 (by simp [ShapeSlot]) subtotal
  have widthA := basisMeterPaid hp bg sw.static a ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  obtain ⟨save⟩ := copyIndexPath l h₁ a.grid 50 60 (wa : ℤ) (by simp [h₁])
  have nh : NaturalHeaders h₂ := by
    have stepNat {h : Headers} (pos : NaturalHeaders h) (i : Port) (x : ℕ) : NaturalHeaders (Function.update h i (some (x:ℤ))) := by
      intro j z hz; by_cases e : j=i
      · subst j; simp only [Function.update_self,Option.some.injEq] at hz; subst z; positivity
      · exact pos j z (by simpa [e] using hz)
    exact stepNat (stepNat (stepNat (stepNat (stepNat (stepNat (headersNat p m d) 30 _) 55 _) 56 _) 57 _) 50 _) 60 _
  have pass := iterationPaid hp bg s₂.static s₂.cache B A U full eqA af nh ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  have widthC := basisMeterPaid hp bg s₃.static b ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  have a₅ : Nonempty (Path (ArrayKernel.arithmetic addBase) (l.store h₄ b.grid) (l.store h₅ b.grid)) := by
    have ok : defined addBase h₄ := by simp [defined,addBase,Arith.ready,Arith.update,Arith.val,Arith.dst,
      h₄,h₃,h₂,h₁,tagged,h,active,Function.update_apply]
    simpa [addBase,result,Arith.update,Arith.val,Arith.dst,h₅,h₄,h₃,h₂,h₁,tagged,h,active,subtotal,Function.update_idem] using
      arithPath l b.grid addBase h₄ ok
  have widthV := changeMeterPaid hp bg s₅.static b V (fun _ _ => rfl) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  have tot : subtotal+wv=(w : ℤ) := by dsimp [subtotal,w,chargeWidth,wa,wc,wv,V,wb]; push_cast; ring
  have a₇ : Nonempty (Path (ArrayKernel.arithmetic addTransform) (l.store h₆ b.grid) (l.store h₇ b.grid)) := by
    have ok : defined addTransform h₆ := by simp [defined,addTransform,Arith.ready,h₆,h₅]
    simpa [addTransform,result,Arith.update,Arith.val,Arith.dst,h₇,h₆,h₅,tot] using arithPath l b.grid addTransform h₆ ok
  obtain ⟨bill⟩ := billPath l h₇ b.grid w ops peak (by simp [h₇]) rfl rfl ⟨rfl,rfl⟩
  have saveP := Within.ofStraight ⟨save⟩ (show SlideStraightCost.price (block (copyIndex 50 60))=some 2 from rfl)
  have plus := Within.ofStraight a₅ (show SlideStraightCost.price (ArrayKernel.arithmetic addBase)=some 2 from rfl)
  have trans := Within.ofStraight a₇ (show SlideStraightCost.price (ArrayKernel.arithmetic addTransform)=some 1 from rfl)
  have fee := Within.ofStraight ⟨bill⟩ (show SlideStraightCost.price billCode=some 12 from rfl)
  apply (widthA.seq (saveP.seq (pass.seq (widthC.seq (plus.seq (widthV.seq (trans.seq fee))))))).weaken
  apply headers_inc
  intro i z hz
  by_cases e : i=50 <;> by_cases f : i=60 <;> by_cases g : i=29 <;> by_cases u : i=56 <;> by_cases v : i=57
  all_goals simp_all [out,tagged,h₇,h₆,h₅,h₄,h₃,h₂,h₁,h,active,tag,headers,SizePass.headers,Gram.headers,
    Function.update_apply]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
