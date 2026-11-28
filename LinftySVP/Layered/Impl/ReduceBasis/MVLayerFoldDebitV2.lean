import LinftySVP.Layered.Impl.ReduceBasis.MVLayerInsertDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumMotionDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVFaceDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel FasterSVP.GDD26
set_option maxRecDepth 12000

set_option maxHeartbeats 1100000 in
theorem insert_list_debit {m r B V p s vp tb n a} (h : @Frame m r B V p s vp tb n a)
    (A : Table (r+1)) (tab : Slots.At A tb a) (cap : A.size=n) (i ops pk lp : ℕ) (L : List (Coeff r))
    (src : Packed a lp L) (safe : pointAt tb (r+1) n≤lp) (ptr : a list.val=(lp : ℤ)) (len : a number.val=(L.length : ℤ))
    (idx : a index.val=(i : ℤ)) (cash : Ledger a ops pk) :
    2*Executed.count insertList a ≤ (L.foldlM (C5.layerInsert B i) A).work+(if L=[] then 10 else 0) := by
  classical
  let d := r+1
  let dp := joinedAt tb d n
  let S := insertPrefix B i L A ops pk

  let E (j : Fin L.length) := arithmeticFee (entryFee B (S j.val).out (joinedVector L[j] i))
  have next (j : Fin L.length) : (S (j.val+1)).localOps=(S j.val).localOps+E j := by
    dsimp only [S]; rw [insertPrefix_next]; rw [show
      ((insertPrefix B i L A ops pk j.val >>= fun t => C5.layerInsert B i t L[j])).localOps=
      (S j.val).localOps+(C5.layerInsert B i (S j.val).out L[j]).localOps from rfl,insert_model]; rfl

  let F (j : ℕ) := ((S j).localOps-ops)/2
  have monotone (j : ℕ) (within : j≤L.length) : ops≤(S j).localOps := by
    induction j with
    | zero => rfl
    | succ j ih =>
      let k : Fin L.length := ⟨j,by omega⟩
      rw [next k]; exact (ih (by omega)).trans (Nat.le_add_right ..)
  have delta (j : Fin L.length) : ((S (j.val+1)).localOps-ops)=(S j.val).localOps-ops+E j := by
    rw [next j]; have := monotone j j.isLt.le; omega
  have allow (j : Fin L.length) : F j.val+(5+5)≤F (j.val+1) := by
    dsimp only [F]; rw [delta]
    have per : 64≤E j := Nat.le_mul_of_pos_right _ (pow_pos (by omega) 8)
    omega
  let D := foldWrites tb d n
  let W := insertEachRegs∪parentWords tb d n
  let I (k : ℕ) (v : Memory) := SameOutside D a v ∧ Slots.At (S k).out tb v ∧ (S k).out.size=n ∧ Ledger v (S k).localOps (S k).peak
  have hi := h.base.data.tableHigh
  have ctr : cursors 228 229⊆D := Finset.subset_union_left.trans Finset.subset_union_left
  have sub : W⊆D := Finset.union_subset_union Finset.subset_union_right (by rfl)
  have hdr {b : Memory} (f : SameOutside D a b) (q : R) (free : q.val∉foldRegs) := f q.val (by
    have := q.isLt; simp [D,foldWrites,parentWords,free]; omega)
  have stable (k : ℕ) {b c : Memory} (fr : SameOutside (cursors 228 229) b c) (u : I k b) : I k c :=
    ⟨u.1.trans (fr.mono ctr),u.2.1.keep fr (by decide),u.2.2.1,u.2.2.2.keep fr (by decide) (by decide)⟩
  let os : Ops := [.sub aux rank one,.mul item 228 aux,.add item list item]
  let stepText := seqs [block os,insertBody]
  have each (j : Fin L.length) (v : Memory) (u : I j.val v) (jx : v 228=(j.val : ℤ))
      (_ : v 229=((L.length-j.val : ℕ) : ℤ)) (_ : v 45=1) : ∃ c, Physical stepText v c ∧ SameOutside W v c ∧ I (j.val+1) c ∧ F j.val+(5+5)+Executed.count stepText v≤F (j.val+1) := by
    let b := evalBlock os v
    have stage := Physical.blockRun os v (by simp [os,Named.Op.lower])
    have vb := evalBlock_frame (ops := os) (m := v) (d := ({49,221} : Finset ℕ)) (by
      simp [os,item,aux,writesIn,Op.writeAddress,Named.Op.lower,bank])
    have small : ({49,221} : Finset ℕ)⊆W := (show ({49,221} : Finset ℕ)⊆insertEachRegs by decide).trans Finset.subset_union_left
    have ab := u.1.trans (vb.mono (small.trans sub))
    have fb := h.keep ab (by decide) (fun _ hit => (Finset.mem_Ico.mp hit).1) (by decide)
    have rankV : v 161=((r+1 : ℕ) : ℤ) := (hdr u.1 rank (by decide)).trans h.base.mat.columns
    have listV : v 214=(lp : ℤ) := (hdr u.1 list (by decide)).trans ptr
    have oneV : v 45=1 := (hdr u.1 45 (by decide)).trans h.base.literals.2.1
    have atZ : b item.val=((lp+j.val*r : ℕ) : ℤ) := by
      simp [b,os,rank,one,list,item,aux,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rankV,listV,oneV,jx]
    have packed := src.keep ab (by
      intro k hit; have low := (Finset.mem_Ico.mp hit).1
      have kHi : 257<k := by dsimp [pointAt,joinedAt] at safe; omega
      exact Finset.notMem_union.mpr ⟨fun x => by have g := (show foldRegs⊆Face.bankArea by decide) x; simp [Face.bankArea] at g; omega,
        fun x => by have z := (Finset.mem_Ico.mp x).2; change k<pointAt tb (r+1) n at z; omega⟩)
    have prep : TableInput B (S j.val).out p s tb dp b :=
      ⟨fb.base.mat,fun x y => (fb.base.data.before x y).trans_le (Nat.le_add_right ..),
        by rw [u.2.2.1]; rfl,u.2.1.keep vb (by decide),fb.table,u.2.2.1 ▸ fb.slots,fb.joinedPtr,fb.wb,fb.base.literals⟩
    obtain ⟨c,insert,bc,out,paid⟩ := insert_path prep L[j] atZ ((hdr ab index (by decide)).trans idx) (packed j)
      (Or.inr (Or.inr (by change dp+(r+1)≤lp+j.val*r; change dp+(r+1)≤lp at safe; omega))) _ _ (u.2.2.2.keep vb (by decide) (by decide))
    have incl := write_sub B (S j.val).out (joinedVector L[j] i) tb
    rw [u.2.2.1] at incl
    have vc := (vb.mono small).trans (bc.mono incl)
    have cost := insert_debit prep L[j] atZ ((hdr ab index (by decide)).trans idx) (packed j)
      (Or.inr (Or.inr (by change dp+(r+1)≤lp+j.val*r; change dp+(r+1)≤lp at safe; omega))) _ _ (u.2.2.2.keep vb (by decide) (by decide))
    rw [insert_model] at cost
    change 4*(13+Executed.count insertBody b)≤E j at cost
    have bodyCost : Executed.count stepText v=3+Executed.count insertBody b := by
      change Executed.count (.seq (block os) (.seq insertBody .skip)) v=_
      rw [Executed.seq stage (insert.seq (Physical.skip _)),Executed.seq insert (Physical.skip _),Executed.skip,
        Executed.block os v (by simp [os,Named.Op.lower])]; rfl
    refine ⟨c,stage.seq (insert.seq (Physical.skip _)),vc,⟨u.1.trans (vc.mono sub),?_,?_,?_⟩,?_⟩
    · simpa only [S,insertPrefix_next,Bind.bind] using out
    · simpa only [S,insertPrefix_next,Bind.bind,same_size] using u.2.2.1
    · simpa only [S,insertPrefix_next,Bind.bind] using paid
    · dsimp only [F]; rw [delta,bodyCost]; omega
  have init : I 0 a := ⟨SameOutside.refl _ _,tab,cap,cash⟩
  have free (q : R) (no : q.val∉insertEachRegs) : q.val∉W := by have := q.isLt; simp [W,parentWords,no]; omega
  have pay := Executed.times_charged F 5 allow (by decide) (by decide) (by decide) (by decide)
    (free 228 (by decide)) (free 229 (by decide)) (free 45 (by decide)) stable each a init len h.base.literals.1 h.base.literals.2.1
  let result := L.foldlM (C5.layerInsert B i) A
  have endRun : S L.length=⟨result.out,ops+result.localOps,result.calls,max pk result.peak⟩ := by
    dsimp only [S,insertPrefix]; rw [List.take_length,Face.fold_run]; rfl
  have startF : F 0=0 := by dsimp [F,S,insertPrefix]; simp
  have endF : F L.length=result.localOps/2 := by simp [F,endRun]
  rw [startF,endF] at pay
  change 0+Executed.count insertList a+5*L.length ≤ 5+result.localOps/2 at pay
  change 2*Executed.count insertList a ≤ result.work+_
  have work : result.localOps≤result.work := Nat.le_add_right ..
  split
  · omega
  · rename_i ne; have := List.length_pos_iff.mpr ne; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
