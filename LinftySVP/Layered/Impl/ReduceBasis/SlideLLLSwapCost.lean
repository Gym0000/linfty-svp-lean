import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLSwapRows

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideArrayCost LLL
open Preprocessing FasterSVP.GDD26

def swapFee (m d : ℕ) := 4+((5+(48+6)*m)+(5+(32+6)*d))

theorem hitPaid {p m d} (hp : 257 < p) (bg : Store) (A : Mat m d) (U : Change d)
    (n ops peak wb : ℕ) (i j : Fin d) (hit : badPair (reduceSuffix A 0)=some (i,j)) :
    let l := layout p m d hp bg
    let C := reduceSuffix A 0
    let V := updated A U
    let h := tagged (active p m d (n+1) ops peak wb) (LLLCache.tagValue C)
    Within onHit (l.store h (reducedData A U).grid)
      (l.store (active p m d n ops peak wb) (initialData (swap C i j) (swap V i j)).grid) (swapFee m d) := by
  intro l C V h
  let a := reducedData A U
  obtain ⟨adj,val⟩ := adjacent hit
  have val' : LLLCache.tagValue C=j.val := val
  let h₁ := result hitOps h
  have ok : defined hitOps h := by simp [hitOps,defined,Arith.ready,Arith.update,Arith.dst,Arith.val,h,tagged,active,headers,SizePass.headers,Gram.headers]
  have prep := Within.ofStraight (arithPath l a.grid hitOps h ok) (show SlideStraightCost.price (ArrayKernel.arithmetic hitOps)=some 4 from rfl)
  have hs : Shape p m d h₁ := by
    apply Shape.set _ 30 (by simp [ShapeSlot]) _
    apply Shape.set _ 16 (by simp [ShapeSlot]) _
    apply Shape.set _ 18 (by simp [ShapeSlot]) _
    apply Shape.set _ 61 (by simp [ShapeSlot]) _
    exact (activeShape p m d (n+1) ops peak wb).set 29 (by simp [ShapeSlot]) _
  have iv : h₁ 18=some (i.val : ℤ) := by simp [h₁,hitOps,result,Arith.update,Arith.dst,Arith.val,h,tagged,val',adj]
  have jv : h₁ 16=some (j.val : ℤ) := by simp [h₁,hitOps,result,Arith.update,Arith.dst,Arith.val,h,tagged,val',active,headers,SizePass.headers,Gram.headers]
  let b := {a with gram := {a.gram with basis := swap C i j}}
  have swapA : Within swapCode (l.store h₁ a.grid) (l.store h₁ b.grid) (5+(48+6)*m) := by
    rw [gramStore,gramStore]
    exact basisRows hp (shadow p hp bg a) hs.static.toStatic a.gram i j iv jv ⟨rfl,rfl⟩ rfl
  have g := changeRows hp bg hs.static b V i j iv jv (fun _ _ => rfl) (fun _ _ => rfl) ⟨rfl,rfl⟩
  apply (prep.seq (swapA.seq g)).weaken
  apply Included.trans (b := l.store h₁ (initialData (swap C i j) (swap V i j)).grid)
  · apply headers_inc
    intro t z hz
    by_cases i₁ : t=16 <;> by_cases i₂ : t=18 <;> by_cases q : t=29 <;> by_cases f : t=30 <;> by_cases u : t=61
    all_goals simp [h₁,h,hitOps,result,Arith.update,Arith.dst,Arith.val,tagged,active,
      headers,SizePass.headers,Gram.headers,Function.update_apply,i₁,i₂,q,f,u] at hz ⊢ <;> first | exact hz | contradiction | omega
  · apply Gram.grid_le
    intro k z hx; rcases k with (k|k)|k
    · cases k <;> simp_all [initialData,StateData.grid,SizePass.image,Gram.Data.start,Gram.Data.grid,b,a,reducedData,C]
    · cases k <;> simp_all [initialData,StateData.grid,SizePass.image,SizePass.stage,SizePass.Tables.grid]
    · cases k <;> simp_all [initialData,StateData.grid,StateData.aux]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
