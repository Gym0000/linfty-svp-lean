import LinftySVP.Layered.Impl.ReduceBasis.LLLCharged

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open private C5.ArithmeticProof.bad_adjacent from LinftySVP.Layered.Proofs.C5.Arithmetic

def hitOps : List Arith := [.lit 61 1,.sub 18 29 61,.add 16 29 3,.sub 30 30 61]
def stopOps : List Arith := [.lit 30 0,.lit 61 1,.sub 56 56 61]
def onHit : Text := .seq (ArrayKernel.arithmetic hitOps) (.seq swapCode swapU)
def onStop : Text := ArrayKernel.arithmetic stopOps
def next : Text := .ifPos (Port.reg 29) onHit onStop
def body : Text := .seq chargedIteration next
def loopCode : Text := .whilePos (Port.reg 30) body

def onlyU {m d} (U : Change d) : Grid (Key m d)
  | .inr (.current i j) => some (U i j : ℚ)
  | _ => none

theorem returnU {p m d h} (hp : 257 < p) (bg : Store) (a : StateData m d) (U : Change d)
    (stored : ∀ i j, a.u i j=some (U i j : ℚ)) :
    Included ((layout p m d hp bg).store h (onlyU U)) ((layout p m d hp bg).store h a.grid) := by
  apply Gram.grid_le
  intro k z hx; rcases k with k|k
  · simp [onlyU] at hx
  · cases k <;> simp_all [onlyU,StateData.grid,StateData.aux]

theorem adjacent {m d} {C : Mat m d} {i j} (hit : badPair C=some (i,j)) :
    j.val=i.val+1 ∧ LLLCache.tagValue C=j.val := by
  have h := (C5.ArithmeticProof.bad_adjacent C i j hit).1
  exact ⟨by omega,by simp [LLLCache.tagValue,hit]⟩

theorem stopPath {p m d} (hp : 257 < p) (bg : Store) (A : Mat m d) (U : Change d)
    (n ops peak wb : ℕ) :
    let l := layout p m d hp bg
    let h := tagged (active p m d (n+1) (ops+1) peak wb) 0
    let out := active p m d 0 ops peak wb
    Nonempty (Path onStop (l.store h (reducedData A U).grid) (l.store out (onlyU (updated A U)))) := by
  intro l h out
  let a := reducedData A U
  have ok : defined stopOps h := by simp [stopOps,defined,Arith.ready,Arith.update,Arith.dst,Arith.val,h,tagged,active]
  obtain ⟨run⟩ := arithPath l a.grid stopOps h ok
  refine ⟨run.weaken ((returnU hp bg a (updated A U) (fun _ _ => rfl)).trans ?_)⟩
  apply headers_inc
  intro i z hx
  by_cases ix : i=30 <;> by_cases op : i=56 <;> by_cases tag : i=29 <;> by_cases aux : i=61
  all_goals simp_all [h,out,tagged,active,stopOps,result,Arith.update,Arith.val,Arith.dst,Function.update_apply,
    headers,SizePass.headers,Gram.headers]

theorem hitPath {p m d} (hp : 257 < p) (bg : Store) (A : Mat m d) (U : Change d)
    (n ops peak wb : ℕ) (i j : Fin d) (hit : badPair (reduceSuffix A 0)=some (i,j)) :
    let l := layout p m d hp bg
    let C := reduceSuffix A 0
    let V := updated A U
    let h := tagged (active p m d (n+1) ops peak wb) (LLLCache.tagValue C)
    Nonempty (Path onHit (l.store h (reducedData A U).grid)
      (l.store (active p m d n ops peak wb) (initialData (swap C i j) (swap V i j)).grid)) := by
  intro l C V h
  let a := reducedData A U
  obtain ⟨adj,val⟩ := adjacent hit
  have val' : LLLCache.tagValue C=j.val := val
  let h₁ := result hitOps h
  have ok : defined hitOps h := by simp [hitOps,defined,Arith.ready,Arith.update,Arith.dst,Arith.val,h,tagged,active,headers,SizePass.headers,Gram.headers]
  obtain ⟨prep⟩ := arithPath l a.grid hitOps h ok
  have hs : Shape p m d h₁ := by
    apply Shape.set _ 30 (by simp [ShapeSlot]) _
    apply Shape.set _ 16 (by simp [ShapeSlot]) _
    apply Shape.set _ 18 (by simp [ShapeSlot]) _
    apply Shape.set _ 61 (by simp [ShapeSlot]) _
    exact (activeShape p m d (n+1) ops peak wb).set 29 (by simp [ShapeSlot]) _
  have iv : h₁ 18=some (i.val : ℤ) := by simp [h₁,hitOps,result,Arith.update,Arith.dst,Arith.val,h,tagged,val',adj]
  have jv : h₁ 16=some (j.val : ℤ) := by simp [h₁,hitOps,result,Arith.update,Arith.dst,Arith.val,h,tagged,val',active,headers,SizePass.headers,Gram.headers]
  let b := {a with gram := {a.gram with basis := swap C i j}}
  have swapA : Nonempty (Row l h₁ swapCode a.grid b.grid) := by
    unfold Row
    rw [gramStore,gramStore]
    exact swapPath hp (shadow p hp bg a) hs.static.toStatic a.gram i j iv jv ⟨rfl,rfl⟩ rfl
  obtain ⟨f⟩ := swapA
  obtain ⟨g⟩ := swapUPath hp bg hs.static b V i j iv jv (fun _ _ => rfl) (fun _ _ => rfl) ⟨rfl,rfl⟩
  refine ⟨(prep.seq (f.seq g)).weaken ?_⟩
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

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
