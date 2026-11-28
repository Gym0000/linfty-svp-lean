import LinftySVP.Layered.Impl.ReduceBasis.MVPickVisit

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pick
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 10000

def folded {m d} (B : Mat m d) (V : List (Coeff d)) := V.foldlM (action B) none
def scanned {m d} (B : Mat m d) (V : List (Coeff d)) (ops pk k : ℕ) :=
  (V.take k).foldl (fun r z => r >>= fun x => action B x z) (⟨none,ops,[],pk⟩ : Run (Acc d))
theorem model {m d} (B : Mat m d) (V : List (Coeff d)) :
    C5.pick B V=⟨((folded B V).out.map Prod.snd).getD 0,(folded B V).localOps,[],(folded B V).peak⟩ := by
  have calls (xs : List (Coeff d)) (x : Acc d) : (xs.foldlM (action B) x).calls=[] := by
    induction xs generalizing x with
    | nil => rfl
    | cons z zs ih => rw [List.foldlM_cons]; simp [Bind.bind,action,C5.arithmetic,ih]
  have full : (folded B V).calls=[] := calls V none
  change (folded B V >>= fun b => pure ((b.map Prod.snd).getD 0))=_
  simp [Bind.bind,Pure.pure,paid,full]

theorem scanned_next {m d} (B : Mat m d) (V : List (Coeff d)) (ops pk : ℕ) (i : Fin V.length) :
    scanned B V ops pk (i.val+1)=(scanned B V ops pk i.val >>= fun x => action B x V[i]) := by
  unfold scanned; rw [List.take_succ_eq_append_getElem i.isLt,List.foldl_append]; rfl
theorem full {m d} (B : Mat m d) (V : List (Coeff d)) (ops pk : ℕ) :
    scanned B V ops pk V.length=⟨(folded B V).out,ops+(folded B V).localOps,(folded B V).calls,max pk (folded B V).peak⟩ := by
  unfold scanned; rw [List.take_length,Face.fold_run]; rfl

theorem body_path {m d p s vp : ℕ} {v : Memory} (B : Mat m d) (V : List (Coeff d)) (mat : BasisAt B p s v)
    (wid : v wb.val=(width B : ℤ)) (lit : Literals v) (fac : v facets.val=(vp : ℤ)) (ct : v count.val=(V.length : ℤ))
    (hi : 257<vp) (vecs : ∀ j : Fin V.length, CoeffAt v (vp+j.val*d) V[j]) (ops pk : ℕ) (meter : Ledger v ops pk) :
    ∃ u, Physical body v u ∧ SameOutside writes v u ∧
      (∃ p : ℕ, u winner.val=(p : ℤ) ∧ CoeffAt u p (C5.pick B V).out) ∧
      Ledger u (ops+(C5.pick B V).localOps) (max pk (C5.pick B V).peak) := by
  let res := scanned B V ops pk
  let P (i : ℕ) (a : Memory) := Chosen a (res i).out ∧ Ledger a (res i).localOps (res i).peak
  let a := v.update 146 0
  obtain ⟨init, fr⟩ := Physical.atomFrame (.const winner 0) v 146
  have la := local_literals (fr.mono (by decide : ({146} : Finset ℕ)⊆locals 147)) lit
  obtain ⟨u,run,frame,chosen,paid⟩ := framedTimes 148 149 count step V.length writes visitWrites P
    (fr.mono (by decide)) ⟨by change a 146=0; simp [a],meter.keep fr (by decide) (by decide)⟩
    ((fr _ (by decide)).trans ct) la.1 la.2.1
    (fun _ _ _ f h => ⟨h.1.keep f (by decide) (by decide) (by decide) (by decide),h.2.keep f (by decide) (by decide)⟩)
    (fun i _ prior state ix => by
      obtain ⟨b,go,fr,out,fee⟩ := visit_path B V[i] (res i.val) (mat.keepBank prior (by decide) (by decide))
        (local_literals (prior.mono (by decide : writes⊆locals 256)) lit) ((prior _ (by decide)).trans wid) ix ((prior _ (by decide)).trans fac)
        hi ((vecs i).keep (by decide : 256≤257) (prior.mono (by decide))) state.1 state.2
      exact ⟨_,go,fr,by simpa only [res,scanned_next] using out,by simpa only [res,scanned_next] using fee⟩)
  have out : Chosen u (folded B V).out := by simpa only [res,full] using chosen
  rw [model]
  refine ⟨_,init.seq (run.seq (Physical.skip _)),frame,?_,by simpa only [res,full] using paid⟩
  cases eq : (folded B V).out with
  | none => rw [eq] at out; exact ⟨0,out,Or.inl ⟨rfl,rfl⟩⟩
  | some x =>
    obtain ⟨q,z⟩ := x
    rw [eq] at out
    obtain ⟨_,p,_,ptr,atZ⟩ := out
    exact ⟨p,ptr,atZ⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pick
