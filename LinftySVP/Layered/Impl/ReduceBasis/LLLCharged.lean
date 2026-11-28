import LinftySVP.Layered.Impl.ReduceBasis.LLLLedger

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def addBase : List Arith := [.add 60 60 50,.add 60 60 55]
def addTransform : List Arith := [.add 60 60 50]
def chargedIteration : Text := .seq basisWidth (.seq (block (copyIndex 50 60)) (.seq iteration
  (.seq basisWidth (.seq (ArrayKernel.arithmetic addBase) (.seq changeWidth
    (.seq (ArrayKernel.arithmetic addTransform) billCode))))))

theorem chargedPath {p m d} (hp : 257 < p) (bg : Store) (B A : Mat m d) (U : Change d)
    (n ops peak : ℕ) :
    let l := layout p m d hp bg
    let w₀ := C5.width B
    let C := reduceSuffix A 0
    let w := chargeWidth B A C (updated A U)
    let h := active p m d n ops peak w₀
    let h' := tagged (active p m d n (ops+arithmeticFee w) (max peak w) w₀) (LLLCache.tagValue C)
    Nonempty (Path chargedIteration (l.store h (initialData A U).grid) (l.store h' (reducedData A U).grid)) := by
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
  obtain ⟨widthA⟩ := basisWidthPath hp bg sw.static a ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  obtain ⟨save⟩ := copyIndexPath l h₁ a.grid 50 60 (wa : ℤ) (by simp [h₁])
  obtain ⟨pass⟩ := iterationPath hp bg s₂.static s₂.cache A U ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  obtain ⟨widthC⟩ := basisWidthPath hp bg s₃.static b ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  have a₅ : Nonempty (Path (ArrayKernel.arithmetic addBase) (l.store h₄ b.grid) (l.store h₅ b.grid)) := by
    have ok : defined addBase h₄ := by simp [defined,addBase,Arith.ready,Arith.update,Arith.val,Arith.dst,
      h₄,h₃,h₂,h₁,tagged,h,active,Function.update_apply]
    simpa [addBase,result,Arith.update,Arith.val,Arith.dst,h₅,h₄,h₃,h₂,h₁,tagged,h,active,subtotal,Function.update_idem] using
      arithPath l b.grid addBase h₄ ok
  obtain ⟨widthV⟩ := changeWidthPath hp bg s₅.static b V (fun _ _ => rfl) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  have tot : subtotal+wv=(w : ℤ) := by dsimp [subtotal,w,chargeWidth,wa,wc,wv,V,wb]; push_cast; ring
  have a₇ : Nonempty (Path (ArrayKernel.arithmetic addTransform) (l.store h₆ b.grid) (l.store h₇ b.grid)) := by
    have ok : defined addTransform h₆ := by simp [defined,addTransform,Arith.ready,h₆,h₅]
    simpa [addTransform,result,Arith.update,Arith.val,Arith.dst,h₇,h₆,h₅,tot] using arithPath l b.grid addTransform h₆ ok
  obtain ⟨bill⟩ := billPath l h₇ b.grid w ops peak (by simp [h₇]) rfl rfl ⟨rfl,rfl⟩
  refine ⟨(widthA.seq (save.seq (pass.seq (widthC.seq ((Classical.choice a₅).seq
    (widthV.seq ((Classical.choice a₇).seq bill))))))).weaken ?_⟩
  apply headers_inc
  intro i z hz
  by_cases e : i=50 <;> by_cases f : i=60 <;> by_cases g : i=29 <;> by_cases u : i=56 <;> by_cases v : i=57
  all_goals simp_all [out,tagged,h₇,h₆,h₅,h₄,h₃,h₂,h₁,h,active,tag,headers,SizePass.headers,Gram.headers,
    Function.update_apply]

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
