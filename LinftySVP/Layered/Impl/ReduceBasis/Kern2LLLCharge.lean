import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLPass
import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLMul
import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLBill

/-! One charged LLL pass (`LLL.chargedIteration`) reduced to the bad-pair
choice `LLLCache.code`. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 Kern

set_option maxHeartbeats 2000000 in
/-- One charged LLL pass (`LLL.chargedIteration`, the `pass` field of
`LLLParts` at fuel `n` and ledger `ops`) from its numerical body
`LLL.iteration` and its ledger update `LLL.billCode`; the three meters, the
index copy and the two header additions are discharged. -/
theorem passT {T X p m d : ℕ} (hp : 257<p) (B A : Mat m d) (U : Change d) (n ops pk : ℕ)
    (hd : 0<d) (lim : LLL.limit p m d ≤ T) (hX : T.size ≤ X) (two : 2 ≤ X) (mT : m ≤ T)
    (wA : ∀ i j, Rational.Width (A i j) X) (wC : ∀ i j, Rational.Width (reduceSuffix A 0 i j) X)
    (wV : ∀ i j, Rational.Width (LLL.updated A U i j : ℚ) X)
    (wW : bits ((LLL.chargeWidth B A (reduceSuffix A 0) (LLL.updated A U) : ℕ) : ℤ) ≤ X) :
    let l := LLL.layout p m d hp (fun _ => none)
    let wb := C5.width B
    let C := reduceSuffix A 0
    let V := LLL.updated A U
    let w := LLL.chargeWidth B A C V
    let wa := C5.width A
    let wc := C5.width C
    let wv := C5.width (intMatrixRat V)
    let tag := LLLCache.tagValue C
    let a := LLL.initialData A U
    let b := LLL.reducedData A U
    let h := LLL.active p m d n ops pk wb
    let h₂ := Function.update (Function.update h (50 : Port) (some (wa : ℤ))) (60 : Port) (some (wa : ℤ))
    let h₃ := LLL.tagged h₂ tag
    let h₇ := Function.update (Function.update (Function.update (Function.update h₃
      (50 : Port) (some (wc : ℤ))) (60 : Port) (some ((wa : ℤ)+wc+wb))) (50 : Port) (some (wv : ℤ))) (60 : Port) (some (w : ℤ))
    let out := Function.update (Function.update h₇ 56 (some ((ops+arithmeticFee w : ℕ) : ℤ))) 57
      (some ((max pk w : ℕ) : ℤ))
    TPath T X LLL.iteration (l.store h₂ a.grid) (l.store h₃ b.grid) →
    TPath T X LLL.billCode (l.store h₇ b.grid) (l.store out b.grid) →
    TPath T X LLL.chargedIteration (l.store h a.grid)
      (l.store (LLL.tagged (LLL.active p m d n (ops+arithmeticFee w) (max pk w) wb) tag) b.grid) := by
  intro l wb C V w wa wc wv tag a b h h₂ h₃ h₇ out iter bill
  obtain ⟨hT,dT⟩ := limit_bounds hp lim
  let h₁ := Function.update h (50 : Port) (some (wa : ℤ))
  let h₄ := Function.update h₃ (50 : Port) (some (wc : ℤ))
  let subtotal := (wa : ℤ)+wc+wb
  let h₅ := Function.update h₄ (60 : Port) (some subtotal)
  let h₆ := Function.update h₅ (50 : Port) (some (wv : ℤ))
  have hw : ((w : ℕ) : ℤ)=wb+wa+wc+wv := by
    simp only [w,wb,wa,wc,wv,C,V,LLL.chargeWidth]; push_cast; ring
  have wW' : bits ((w : ℕ) : ℤ) ≤ X := wW
  have b1 : bits (wa : ℤ) ≤ X := small_bits (z := (wa : ℤ)) (by positivity) (by rw [hw]; omega) wW'
  have b2 : bits (wc : ℤ) ≤ X := small_bits (z := (wc : ℤ)) (by positivity) (by rw [hw]; omega) wW'
  have b4 : bits (wb : ℤ) ≤ X := small_bits (z := (wb : ℤ)) (by positivity) (by rw [hw]; omega) wW'
  have b6 : bits (wv : ℤ) ≤ X := small_bits (z := (wv : ℤ)) (by positivity) (by rw [hw]; omega) wW'
  have sw := LLL.activeShape p m d n ops pk wb
  have s₂ := (sw.set 50 (by simp [LLL.ShapeSlot]) (wa : ℤ)).set 60 (by simp [LLL.ShapeSlot]) (wa : ℤ)
  have s₃ := s₂.set 29 (by simp [LLL.ShapeSlot]) (tag : ℤ)
  have s₅ := (s₃.set 50 (by simp [LLL.ShapeSlot]) (wc : ℤ)).set 60 (by simp [LLL.ShapeSlot]) subtotal
  have widthA : TPath T X LLL.basisWidth (l.store h a.grid) (l.store h₁ a.grid) :=
    basisMeterT hp _ sw a ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ hd lim hX two mT wA b1
  have save : TPath T X (block (copyIndex 50 60)) (l.store h₁ a.grid) (l.store h₂ a.grid) :=
    TPath.ofB (moveB l h₁ a.grid (fun _ _ x => x) (Port.reg 50) 60 (wa : ℤ) (by simp [h₁])
      (by decide) hT b1)
  have widthC : TPath T X LLL.basisWidth (l.store h₃ b.grid) (l.store h₄ b.grid) :=
    basisMeterT hp _ s₃ b ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ hd lim hX two mT wC b2
  have e60 : h₄ 60=some (wa : ℤ) := by simp [h₄,h₃,h₂,LLL.tagged]
  have e50 : h₄ 50=some (wc : ℤ) := by simp [h₄]
  have e55 : h₄ 55=some (wb : ℤ) := by simp [h₄,h₃,h₂,h,LLL.tagged,LLL.active]
  have a₅ : TPath T X (ArrayKernel.arithmetic LLL.addBase) (l.store h₄ b.grid) (l.store h₅ b.grid) := by
    have ok : defined LLL.addBase h₄ := by simp [defined,LLL.addBase,Arith.ready,Arith.update,Arith.val,Arith.dst,
      h₄,h₃,h₂,h,LLL.tagged,LLL.active]
    have bd : ArithBd X LLL.addBase h₄ := by
      simp only [LLL.addBase,ArithBd,Arith.update,Arith.val,Arith.dst,e60,e50,Option.getD_some,
        Function.update_of_ne (show (55 : Port)≠(60 : Port) by decide),e55]
      exact ⟨⟨b1,b2⟩,⟨small_bits (z := (wa : ℤ)+wc) (by omega) (by rw [hw]; omega) wW',b4⟩,trivial⟩
    have run := TPath.ofB (arithB l b.grid hT LLL.addBase h₄ ok bd)
    have eq : result LLL.addBase h₄=h₅ := by
      simp only [result,LLL.addBase,Arith.update,Arith.val,Arith.dst,e60,e50,Option.getD_some,
        Function.update_of_ne (show (55 : Port)≠(60 : Port) by decide),e55,Function.update_self,
        Function.update_idem,h₅,subtotal]
    rw [eq] at run
    exact run
  have widthV : TPath T X LLL.changeWidth (l.store h₅ b.grid) (l.store h₆ b.grid) :=
    changeMeterT hp _ s₅ b V (fun _ _ => rfl) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ hd lim hX two wV b6
  have f60 : h₆ 60=some subtotal := by simp [h₆,h₅]
  have f50 : h₆ 50=some (wv : ℤ) := by simp [h₆]
  have a₇ : TPath T X (ArrayKernel.arithmetic LLL.addTransform) (l.store h₆ b.grid) (l.store h₇ b.grid) := by
    have ok : defined LLL.addTransform h₆ := by simp [defined,LLL.addTransform,Arith.ready,h₆,h₅]
    have bd : ArithBd X LLL.addTransform h₆ := by
      simp only [LLL.addTransform,ArithBd,Arith.update,Arith.val,Arith.dst,f60,f50,Option.getD_some]
      exact ⟨⟨small_bits (z := (wa : ℤ)+wc+wb) (by omega) (by rw [hw]; omega) wW',b6⟩,trivial⟩
    have tot : subtotal+wv=(w : ℤ) := by rw [hw]; dsimp only [subtotal]; ring
    have run := TPath.ofB (arithB l b.grid hT LLL.addTransform h₆ ok bd)
    have eq : result LLL.addTransform h₆=h₇ := by
      simp only [result,LLL.addTransform,Arith.update,Arith.val,Arith.dst,f60,f50,Option.getD_some,tot]
      rfl
    rw [eq] at run
    exact run
  refine (widthA.seq (save.seq (iter.seq (widthC.seq (a₅.seq (widthV.seq (a₇.seq bill))))))).weaken ?_
  apply headers_inc
  intro i z hz
  by_cases e : i=50 <;> by_cases f : i=60 <;> by_cases g : i=29 <;> by_cases u : i=56 <;> by_cases v : i=57
  all_goals simp_all [out,LLL.tagged,h₇,h₆,h₅,h₄,h₃,h₂,h₁,h,LLL.active,tag,LLL.headers,SizePass.headers,Gram.headers,
    Function.update_apply]

/-- One charged LLL pass from the bad-pair choice `LLLCache.code` and the
ledger update `LLL.billCode` alone: meters, size reduction, transform
product, plane copies, index copy and header additions are all discharged. -/
theorem passPiecesT {T X W W' p m d : ℕ} (hp : 257<p) (B A : Mat m d) (U : Change d) (n ops pk : ℕ)
    (hd : 0<d) (lim : LLL.limit p m d ≤ T) (hX : T.size ≤ X) (two : 2 ≤ X) (mT : m ≤ T)
    (wA : ∀ i j, Rational.Width (A i j) X) (wC : ∀ i j, Rational.Width (reduceSuffix A 0 i j) X)
    (wV : ∀ i j, Rational.Width (LLL.updated A U i j : ℚ) X)
    (wW : bits ((LLL.chargeWidth B A (reduceSuffix A 0) (LLL.updated A U) : ℕ) : ℤ) ≤ X)
    (wd : Widths m W X) (SW : SizeWidth A 0 W)
    (uw : ∀ i j, Rational.Width (U i j : ℚ) W') (rw' : ∀ i j, Rational.Width (sizeReductionChange A 0 i j : ℚ) W')
    (hD : 1+d*(2*W'+1) ≤ X) :
    let l := LLL.layout p m d hp (fun _ => none)
    let wb := C5.width B
    let C := reduceSuffix A 0
    let V := LLL.updated A U
    let w := LLL.chargeWidth B A C V
    let wa := C5.width A
    let wc := C5.width C
    let wv := C5.width (intMatrixRat V)
    let tag := LLLCache.tagValue C
    let a := LLL.initialData A U
    let b := LLL.reducedData A U
    let h := LLL.active p m d n ops pk wb
    let h₂ := Function.update (Function.update h (50 : Port) (some (wa : ℤ))) (60 : Port) (some (wa : ℤ))
    let h₃ := LLL.tagged h₂ tag
    let h₇ := Function.update (Function.update (Function.update (Function.update h₃
      (50 : Port) (some (wc : ℤ))) (60 : Port) (some ((wa : ℤ)+wc+wb))) (50 : Port) (some (wv : ℤ))) (60 : Port) (some (w : ℤ))
    let out := Function.update (Function.update h₇ 56 (some ((ops+arithmeticFee w : ℕ) : ℤ))) 57
      (some ((max pk w : ℕ) : ℤ))
    TPath T X LLLCache.code (l.store h₂ b.grid) (l.store h₃ b.grid) →
    TPath T X LLL.billCode (l.store h₇ b.grid) (l.store out b.grid) →
    TPath T X LLL.chargedIteration (l.store h a.grid)
      (l.store (LLL.tagged (LLL.active p m d n (ops+arithmeticFee w) (max pk w) wb) tag) b.grid) := by
  intro l wb C V w wa wc wv tag a b h h₂ h₃ h₇ out choose bill
  have sw := LLL.activeShape p m d n ops pk wb
  have s₂ := (sw.set 50 (by simp [LLL.ShapeSlot]) (wa : ℤ)).set 60 (by simp [LLL.ShapeSlot]) (wa : ℤ)
  have iter := iterChooseT hp (fun _ => none) s₂ A U wd SW ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ hd lim hX mT
    wC wV uw rw' hD choose
  exact passT hp B A U n ops pk hd lim hX two mT wA wC wV wW iter bill

/-- The `pass` field of `LLLParts` at one state, from the bad-pair choice
`LLLCache.code` alone (the ledger update is `billT`). -/
theorem passChooseT {T X W W' p m d : ℕ} (hp : 257<p) (B A : Mat m d) (U : Change d) (n ops pk : ℕ)
    (hd : 0<d) (lim : LLL.limit p m d ≤ T) (hX : T.size ≤ X) (two : 2 ≤ X) (mT : m ≤ T)
    (wA : ∀ i j, Rational.Width (A i j) X) (wC : ∀ i j, Rational.Width (reduceSuffix A 0 i j) X)
    (wV : ∀ i j, Rational.Width (LLL.updated A U i j : ℚ) X)
    (wW : bits ((LLL.chargeWidth B A (reduceSuffix A 0) (LLL.updated A U) : ℕ) : ℤ) ≤ X)
    (wd : Widths m W X) (SW : SizeWidth A 0 W)
    (uw : ∀ i j, Rational.Width (U i j : ℚ) W') (rw' : ∀ i j, Rational.Width (sizeReductionChange A 0 i j : ℚ) W')
    (hD : 1+d*(2*W'+1) ≤ X)
    (wF : bits ((ops+1+arithmeticFee (LLL.chargeWidth B A (reduceSuffix A 0) (LLL.updated A U)) : ℕ) : ℤ) ≤ X)
    (wpk : bits (pk : ℤ) ≤ X)
    (wdiff : bits ((LLL.chargeWidth B A (reduceSuffix A 0) (LLL.updated A U) : ℤ)-pk) ≤ X) :
    let l := LLL.layout p m d hp (fun _ => none)
    let wb := C5.width B
    let C := reduceSuffix A 0
    let V := LLL.updated A U
    let w := LLL.chargeWidth B A C V
    let wa := C5.width A
    let tag := LLLCache.tagValue C
    let h₂ := Function.update (Function.update (LLL.active p m d (n+1) (ops+1) pk wb) (50 : Port) (some (wa : ℤ)))
      (60 : Port) (some (wa : ℤ))
    TPath T X LLLCache.code (l.store h₂ (LLL.reducedData A U).grid) (l.store (LLL.tagged h₂ tag) (LLL.reducedData A U).grid) →
    TPath T X LLL.chargedIteration (l.store (LLL.active p m d (n+1) (ops+1) pk wb) (LLL.initialData A U).grid)
      (l.store (LLL.tagged (LLL.active p m d (n+1) (ops+arithmeticFee w+1) (max pk w) wb) tag)
        (LLL.reducedData A U).grid) := by
  intro l wb C V w wa tag h₂ choose
  rw [show ops+arithmeticFee w+1=ops+1+arithmeticFee w by omega]
  exact passPiecesT hp B A U (n+1) (ops+1) pk hd lim hX two mT wA wC wV wW wd SW uw rw' hD choose
    (billT l _ _ w (ops+1) pk rfl rfl rfl ⟨rfl,rfl⟩ (limit_bounds hp lim).1 wF wpk wW wdiff)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
