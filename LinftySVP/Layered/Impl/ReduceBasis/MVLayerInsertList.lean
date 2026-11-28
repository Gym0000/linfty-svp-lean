import LinftySVP.Layered.Impl.ReduceBasis.MVLayerChild

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def insertEachRegs := insert item.val insertRegs
def foldRegs := cursors 228 229 ∪ insertEachRegs
def parentWords (tb d n : ℕ) := Finset.Ico tb (pointAt tb d n)
def foldWrites (tb d n : ℕ) := foldRegs∪parentWords tb d n

def insertPrefix {m r} (B : Mat m (r+1)) (i : ℕ) (L : List (Coeff r)) (A : Table (r+1)) (ops pk k : ℕ) :=
  (L.take k).foldl (fun R x => R >>= fun T => C5.layerInsert B i T x) (⟨A,ops,[],pk⟩ : Run (Table (r+1)))
theorem insertPrefix_next {m r} (B : Mat m (r+1)) (i : ℕ) (L : List (Coeff r)) (A : Table (r+1)) (ops pk : ℕ)
    (j : Fin L.length) : insertPrefix B i L A ops pk (j.val+1)=
      (insertPrefix B i L A ops pk j.val >>= fun T => C5.layerInsert B i T L[j]) := by
  unfold insertPrefix; rw [List.take_succ_eq_append_getElem j.isLt,List.foldl_append]; rfl
theorem same_size {m r} (B : Mat m (r+1)) (i : ℕ) (A : Table (r+1)) (z : Coeff r) : (C5.layerInsert B i A z).out.size=A.size := by
  simp only [insert_model,C5.arithmetic,insertResult]; split <;> simp

theorem write_sub {m d} (B : Mat m d) (A : Table d) (z : Coeff d) (tb : ℕ) :
    insertWrites B A z (joinedAt tb d A.size) tb⊆insertEachRegs∪parentWords tb d A.size := by
  intro i hit
  rcases Finset.mem_union.mp hit with f|g
  · rcases Finset.mem_union.mp f with reg|heap
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem reg)
    · apply Finset.mem_union_right; simp [parentWords,pointAt,joinedAt,words] at heap ⊢; omega
  · rcases Finset.mem_union.mp g with reg|heap
    · exact Finset.mem_union_left _ ((by decide : writeRegs⊆insertEachRegs) reg)
    · change i∈(if Relax.eligible B 0 (C5.score B 0 z) A (C5.parity z) then words (Slots.atIndex tb d (C5.parity z)) (d+1) else ∅) at heap
      by_cases good : Relax.eligible B 0 (C5.score B 0 z) A (C5.parity z)=true
      · have inside : C5.parity z<A.size := by by_contra hn; simp [Relax.eligible,hn] at good
        have lim := Nat.mul_le_mul_right (d+1) (Nat.succ_le_of_lt inside)
        rw [Nat.succ_mul] at lim
        apply Finset.mem_union_right; simp [good,words,Slots.atIndex] at heap; simp [parentWords,pointAt,joinedAt]; omega
      · simp [good] at heap

theorem insert_list_path {m r B V p s vp tb n a} (h : @Frame m r B V p s vp tb n a)
    (A : Table (r+1)) (tab : Slots.At A tb a) (cap : A.size=n) (i ops pk lp : ℕ) (L : List (Coeff r))
    (src : Packed a lp L) (safe : pointAt tb (r+1) n≤lp) (ptr : a list.val=(lp : ℤ)) (len : a number.val=(L.length : ℤ))
    (idx : a index.val=(i : ℤ)) (cash : Ledger a ops pk) :
    let result := L.foldlM (C5.layerInsert B i) A
    ∃ b, Physical insertList a b ∧ SameOutside (foldWrites tb (r+1) n) a b ∧ Slots.At result.out tb b ∧
      result.out.size=n ∧ Ledger b (ops+result.localOps) (max pk result.peak) := by
  intro result
  let d := r+1
  let dp := joinedAt tb d n
  let S := insertPrefix B i L A ops pk
  let D := foldWrites tb d n
  let W := insertEachRegs∪parentWords tb d n
  let I (k : ℕ) (v : Memory) := Slots.At (S k).out tb v ∧ (S k).out.size=n ∧ Ledger v (S k).localOps (S k).peak
  have hi := h.base.data.tableHigh
  have ctr : cursors 228 229⊆D := Finset.subset_union_left.trans Finset.subset_union_left
  have sub : W⊆D := Finset.union_subset_union Finset.subset_union_right (by rfl)
  have hdr {b : Memory} (f : SameOutside D a b) (q : R) (free : q.val∉foldRegs) := f q.val (by
    have := q.isLt; simp [D,foldWrites,parentWords,free]; omega)
  let os : Ops := [.sub aux rank one,.mul item 228 aux,.add item list item]
  let stepText := seqs [block os,insertBody]
  have free (q : R) (no : q.val∉insertEachRegs) : q.val∉W := by have := q.isLt; simp [W,parentWords,no]; omega
  obtain ⟨b,exec,frame,endState⟩ := framedTimes 228 229 number stepText L.length D W I
    (SameOutside.refl _ a) ⟨tab,cap,cash⟩ len h.base.literals.1 h.base.literals.2.1
    (free := ⟨free 228 (by decide),free 229 (by decide),free 45 (by decide)⟩) (controls := ctr) (writes := sub)
    (fun _ _ _ f s => ⟨s.1.keep f (by decide),s.2.1,s.2.2.keep f (by decide) (by decide)⟩)
    (fun j v prior state jx => by
      change v 228=(j.val : ℤ) at jx
      let b := evalBlock os v
      obtain ⟨stage, vb⟩ := Physical.blockFrame os v {49,221}
      have small : ({49,221} : Finset ℕ)⊆W := (show ({49,221} : Finset ℕ)⊆insertEachRegs by decide).trans Finset.subset_union_left
      have ab := prior.trans (vb.mono (small.trans sub))
      have fb := h.keep ab (by decide) (fun _ hit => (Finset.mem_Ico.mp hit).1) (by decide)
      have rankV : v 161=((r+1 : ℕ) : ℤ) := (hdr prior rank (by decide)).trans h.base.mat.columns
      have listV : v 214=(lp : ℤ) := (hdr prior list (by decide)).trans ptr
      have oneV : v 45=1 := (hdr prior 45 (by decide)).trans h.base.literals.2.1
      have atZ : b item.val=((lp+j.val*r : ℕ) : ℤ) := by
        simp [b,os,rank,one,list,item,aux,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rankV,listV,oneV,jx]
      have packed := src.keep ab (by
        intro k hit; have low := (Finset.mem_Ico.mp hit).1
        have kHi : 257<k := by dsimp [pointAt,joinedAt] at safe; omega
        exact Finset.notMem_union.mpr ⟨fun x => by have g := (show foldRegs⊆Face.bankArea by decide) x; simp [Face.bankArea] at g; omega,
          fun x => by have z := (Finset.mem_Ico.mp x).2; change k<pointAt tb (r+1) n at z; omega⟩)
      have prep : TableInput B (S j.val).out p s tb dp b :=
        ⟨fb.base.mat,fun x y => (fb.base.data.before x y).trans_le (Nat.le_add_right ..),
          by rw [state.2.1]; rfl,state.1.keep vb (by decide),fb.table,state.2.1 ▸ fb.slots,fb.joinedPtr,fb.wb,fb.base.literals⟩
      obtain ⟨c,insert,bc,out,paid⟩ := insert_path prep L[j] atZ ((hdr ab index (by decide)).trans idx) (packed j)
        (Or.inr (Or.inr (by change dp+(r+1)≤lp+j.val*r; change dp+(r+1)≤lp at safe; omega))) _ _ (state.2.2.keep vb (by decide) (by decide))
      have incl := write_sub B (S j.val).out (joinedVector L[j] i) tb
      rw [state.2.1] at incl
      have vc := (vb.mono small).trans (bc.mono incl)
      exact ⟨c,stage.seq (insert.seq (Physical.skip _)),vc,by simpa only [S,insertPrefix_next,Bind.bind] using out,
        by simpa only [S,insertPrefix_next,Bind.bind,same_size] using state.2.1,by simpa only [S,insertPrefix_next,Bind.bind] using paid⟩)
  have endRun : S L.length=⟨result.out,ops+result.localOps,result.calls,max pk result.peak⟩ := by
    dsimp only [S,insertPrefix]; rw [List.take_length,Face.fold_run]; rfl
  exact ⟨_,exec,frame,by simpa only [endRun] using endState.1,by simpa only [endRun] using endState.2.1,
    by simpa only [endRun] using endState.2.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
