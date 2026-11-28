import LinftySVP.Layered.Impl.ReduceBasis.MVPopSlot

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pop
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def action {m d} (B : Mat m d) (t : Point m) (A : Table d) (x : Best d) (i : ℕ) :=
  match A[i]?.join with
  | some (z,true) => C5.arithmetic (width B+pwidth t+zwidth z) (select x i (C5.score B t z) z)
  | _ => paid 2 x
def initial (d ops pk : ℕ) : Run (Best d) := ⟨none,ops,[],pk⟩
def scanned {m d} (B : Mat m d) (t : Point m) (A : Table d) (ops pk k : ℕ) :=
  (List.range k).foldl (fun r i => r >>= fun x => action B t A x i) (initial d ops pk)
theorem next {m d} (B : Mat m d) (t : Point m) (A : Table d) (ops pk : ℕ) (i : Fin A.size) :
    scanned B t A ops pk (i.val+1)=update B t (scanned B t A ops pk i.val) i.val A[i] := by
  unfold scanned
  rw [List.range_succ,List.foldl_append]
  simp only [List.foldl_cons,List.foldl_nil,action,Array.getElem?_eq_getElem i.isLt,Option.join_some]
  rcases h : A[i] with _|⟨z,b⟩
  · rfl
  · cases b <;> rfl

theorem action_eq {m d} (B : Mat m d) (t : Point m) (A : Table d) :
    (List.range A.size).foldlM (action B t A) none=C5.popIndex B t A := by
  unfold C5.popIndex
  congr 1
  funext x i
  unfold action
  rcases e : A[i]?.join with _|⟨z,b⟩
  · rfl
  · cases b
    · rfl
    · cases x with
      | none => rfl
      | some best => obtain ⟨j,score,u⟩ := best; rfl

theorem full {m d} (B : Mat m d) (t : Point m) (A : Table d) (ops pk : ℕ) :
    scanned B t A ops pk A.size=⟨(C5.popIndex B t A).out,ops+(C5.popIndex B t A).localOps,
      (C5.popIndex B t A).calls,max pk (C5.popIndex B t A).peak⟩ := by
  unfold scanned
  rw [Face.fold_run,← action_eq B t A]
  rfl

theorem no_calls {m d} (B : Mat m d) (t : Point m) (A : Table d) : (C5.popIndex B t A).calls=[] := by
  have empty (x : Best d) (i : ℕ) : (action B t A x i).calls=[] := by
    unfold action; rcases h : A[i]?.join with _|⟨z,b⟩
    · rfl
    · cases b <;> rfl
  have fold (xs : List ℕ) (x : Best d) : (xs.foldlM (action B t A) x).calls=[] := by
    induction xs generalizing x with
    | nil => rfl
    | cons i xs ih => rw [List.foldlM_cons]; simp [Bind.bind,empty,ih]
  rw [← action_eq]
  exact fold _ _

theorem body_path {m d} (B : Mat m d) (t : Point m) (A : Table d) {p s tp base v}
    (src : Prices B t p s tp v) (tableAt : Slots.At A base v) (ptr : v table.val=(base : ℤ))
    (size : v slots.val=(A.size : ℤ)) (ops pk : ℕ) (meter : Ledger v ops pk) :
    ∃ u, Physical body v u ∧ SameOutside writes v u ∧ Selected u (C5.popIndex B t A).out ∧
      Ledger u (ops+(C5.popIndex B t A).localOps) (max pk (C5.popIndex B t A).peak) := by
  let res := scanned B t A ops pk
  let P (k : ℕ) (a : Memory) := Selected a (res k).out ∧ Ledger a (res k).localOps (res k).peak
  let os := qset score 0 ++ [.const winner 0,.const index 0]
  let a := evalBlock os v
  obtain ⟨start, fr⟩ := Physical.blockFrame os v {144,145,146,147}
  have fa := fr.mono (show ({144,145,146,147} : Finset ℕ)⊆writes by decide)
  have no : a winner.val=0 := by simp [a,os,score,winner,index,qset,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  have la := local_literals (fa.mono (show writes⊆locals 256 by decide)) src.literals
  obtain ⟨b,scan,frame,ans,paid⟩ := framedTimes 148 149 slots visit A.size writes visitWrites P
    fa ⟨no,meter.keep fr (by decide) (by decide)⟩ ((fa _ (by decide)).trans size) la.1 la.2.1
    (fun _ _ _ f h => ⟨selected_keep h.1 f (by decide) (by decide) (by decide) (by decide) (by decide),
      h.2.keep f (by decide) (by decide)⟩) (fun i _ prior h ix => by
      have tab := tableAt.keep prior (by decide)
      obtain ⟨b,st,f,value,bill⟩ := visit_path B t i.val base (src.keep prior (by decide) (by decide)) tab.above
        ((prior _ (by decide)).trans ptr) ix A[i] (tab.entries i) (res i.val) h.1 h.2
      exact ⟨b,st,f,by simpa only [res,next] using value,by simpa only [res,next] using bill⟩)
  exact ⟨b,start.seq (scan.seq (Physical.skip _)),frame,by simpa only [res,full] using ans,by simpa only [res,full] using paid⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pop
