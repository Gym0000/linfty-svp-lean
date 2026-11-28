import LinftySVP.Layered.Impl.ReduceBasis.MVLayerDoneItem

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def donePrefix {m d} (B : Mat m d) (lo : ℚ) (A : Table d) (ops pk k : ℕ) :=
  (A.toList.take k).foldl (fun r e => r >>= fun b => doneAction B lo b e) (⟨true,ops,[],pk⟩ : Run Bool)
theorem done_succ {m d} (B : Mat m d) (lo : ℚ) (A : Table d) (ops pk : ℕ) (i : Fin A.size) :
    donePrefix B lo A ops pk (i.val+1)=(donePrefix B lo A ops pk i.val >>= fun b => doneAction B lo b A[i]) := by
  unfold donePrefix
  rw [List.take_succ_eq_append_getElem (by simpa using i.isLt : i.val<A.toList.length),List.foldl_append]; rfl

theorem done_model {m r} (B : Mat m (r+1)) (lo : ℚ) (A : Table (r+1)) (ops pk : ℕ) :
    let w := C5.layerDone B A lo
    donePrefix B lo A ops pk A.size=⟨w.out,ops+w.localOps,w.calls,max pk w.peak⟩ := by
  unfold donePrefix
  rw [show A.size=A.toList.length from rfl,List.take_length,Face.fold_run]
  have action : (A.foldlM (doneAction B lo) true : Run Bool)=C5.layerDone B A lo := by
    unfold C5.layerDone
    congr 1
    funext x e
    rcases e with _|⟨z,p⟩ <;> rfl
  simp only [Array.foldlM_toList,Bind.bind,action,List.nil_append]

theorem done_path {m r} (B : Mat m (r+1)) (lo : ℚ) (A : Table (r+1)) {tb p s v}
    (mat : BasisAt B p s v) (wB : v wb.val=(width B : ℤ)) (lit : Literals v) (tab : Slots.At A tb v)
    (ptr : v table.val=(tb : ℤ)) (n : v slots.val=(A.size : ℤ)) (bound : Rational.Pair v 218 lo)
    (ops pk : ℕ) (cash : Ledger v ops pk) :
    let result := C5.layerDone B A lo
    ∃ b, Physical doneBody v b ∧ SameOutside doneRegs v b ∧ b finished.val=boolWord result.out ∧
      Ledger b (ops+result.localOps) (max pk result.peak) := by
  intro result
  let S := donePrefix B lo A ops pk
  let P (k : ℕ) (a : Memory) := a finished.val=boolWord (S k).out ∧ Ledger a (S k).localOps (S k).peak
  let a := v.update 220 1
  have init : Physical (op (.const finished 1)) v a := Physical.instruction _ _ (by simp [Named.Op.lower])
  have fr : SameOutside {220} v a := (SameOutside.refl _ _).update (by decide : 220∈({220} : Finset ℕ)) _
  have la := local_literals (fr.mono (by decide : ({220} : Finset ℕ)⊆locals 221)) lit
  obtain ⟨b,loop,frame,value,bill⟩ := framedTimes 148 149 slots doneItem A.size doneRegs doneStepRegs P
    (fr.mono (by decide)) ⟨by simp [S,donePrefix,a,finished,boolWord],cash.keep fr (by decide) (by decide)⟩
    ((fr _ (by decide)).trans n) la.1 la.2.1
    (fun _ _ _ f h => ⟨(f _ (by decide)).trans h.1,h.2.keep f (by decide) (by decide)⟩) (fun i a prior h ix => by
      obtain ⟨b,st,f,value,paid⟩ := done_item_path B lo A tb p s a i (mat.keepBank prior (by decide) (by decide))
        ((prior _ (by decide)).trans wB) (local_literals (prior.mono (by decide : doneRegs⊆locals 256)) lit)
        (tab.keep prior (by decide)) ((prior _ (by decide)).trans ptr) ix (keepPair prior (by decide) (by decide) bound)
        _ _ _ h.1 h.2
      exact ⟨b,st,f,by simpa only [S,done_succ,Bind.bind] using value,by simpa only [S,done_succ,Bind.bind] using paid⟩)
  exact ⟨_,init.seq (loop.seq (Physical.skip _)),frame,by simpa only [S,done_model,result] using value,
    by simpa only [S,done_model,result] using bill⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
