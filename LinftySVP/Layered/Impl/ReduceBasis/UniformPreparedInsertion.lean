import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedIterations
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerInsertList

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open MV.Layer (Frame insertPrefix foldWrites foldRegs insertEachRegs parentWords pointAt joinedAt item index number
  insertBody insertList TableInput insert_path write_sub joinedVector insertPrefix_next same_size)
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def insertionBudget (len r lp : ℕ) (items : Fin len → Budget) : Budget :=
  let b := FragmentIn.maximum Finset.univ items
  let header := max 1 (max len.size (max (r+1).size (lp+len*r).size))
  ⟨SlideMeasure.cost len (3+b.steps), max 257 b.top, max header b.width⟩

/-- Only the individual insertions reached by the actual left fold are
required. In particular, their table, both ledger fields and the source
address are taken from the same prefix. -/
theorem insertListIn {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (p s vp tb n : ℕ)
    (A : Table (r+1)) (i ops pk lp : ℕ) (L : List (Coeff r)) (cap : A.size=n)
    (safe : pointAt tb (r+1) n≤lp) (items : Fin L.length → Budget)
    (kernel : ∀ j : Fin L.length,
      let z := insertPrefix B i L A ops pk j.val
      ∃ E : Finset ℕ, FragmentIn insertBody E
        (fun v => TableInput B z.out p s tb (joinedAt tb (r+1) n) v ∧
          v item.val=((lp+j.val*r:ℕ):ℤ) ∧ v index.val=(i:ℤ) ∧ CoeffAt v (lp+j.val*r) L[j] ∧ Ledger v z.localOps z.peak)
        (fun _ => True) (items j)) :
    FragmentIn insertList (foldWrites tb (r+1) n)
      (fun a => Frame B V p s vp tb n a ∧ Slots.At A tb a ∧ Packed a lp L ∧ a Layer.list.val=(lp:ℤ) ∧
        a number.val=(L.length:ℤ) ∧ a index.val=(i:ℤ) ∧ Ledger a ops pk)
      (fun b => let result := L.foldlM (C5.layerInsert B i) A
        Slots.At result.out tb b ∧ result.out.size=n ∧ Ledger b (ops+result.localOps) (max pk result.peak))
      (insertionBudget L.length r lp items) := by
  rintro w fit a ⟨h,tab,src,ptr,len,idx,cash⟩
  let d := r+1
  let dp := joinedAt tb d n
  let S := insertPrefix B i L A ops pk
  let D := foldWrites tb d n
  let W := insertEachRegs ∪ parentWords tb d n
  let K := FragmentIn.maximum Finset.univ items
  let T := max 257 K.top
  let X := (insertionBudget L.length r lp items).width
  let Inv (k : ℕ) (v : Memory) := SameOutside D a v ∧ Slots.At (S k).out tb v ∧ (S k).out.size=n ∧ Ledger v (S k).localOps (S k).peak
  have hi := h.base.data.tableHigh
  have ctr : cursors 228 229⊆D := Finset.subset_union_left.trans Finset.subset_union_left
  have sub : W⊆D := Finset.union_subset_union Finset.subset_union_right (by rfl)
  have hdr {b : Memory} (f : SameOutside D a b) (q : R) (free : q.val∉foldRegs) := f q.val (by
    have := q.isLt; simp [D,foldWrites,parentWords,free]; omega)
  have stable (k : ℕ) {b c : Memory} (fr : SameOutside (cursors 228 229) b c) (u : Inv k b) : Inv k c :=
    ⟨u.1.trans (fr.mono ctr),u.2.1.keep fr (by decide),u.2.2.1,u.2.2.2.keep fr (by decide) (by decide)⟩
  let os : Ops := [.sub aux rank one,.mul item 228 aux,.add item Layer.list item]
  let stepText := seqs [block os,insertBody]
  have free (q : R) (no : q.val∉insertEachRegs) : q.val∉W := by have := q.isLt; simp [W,parentWords,no]; omega
  have bounds : X = max (max 1 (max L.length.size (max (r+1).size (lp+L.length*r).size))) K.width := rfl
  have step := FragmentIn.times 228 229 number stepText L.length (3+K.steps) T X Inv W (by decide) (by decide)
    (by decide) (by decide) (free 228 (by decide)) (free 229 (by decide)) (free 45 (by decide)) stable
    (le_max_left ..) (by omega) (by
      intro j win fit' v pre
      obtain ⟨u,jx,_,_⟩ := pre
      change v 228=(j.val:ℤ) at jx
      let b := evalBlock os v
      have vb := evalBlock_frame (ops := os) (m := v) (d := ({49,221} : Finset ℕ)) (by
        simp [os,item,aux,writesIn,Op.writeAddress,Named.Op.lower,bank])
      have small : ({49,221} : Finset ℕ)⊆W := (show ({49,221} : Finset ℕ)⊆insertEachRegs by decide).trans Finset.subset_union_left
      have ab := u.1.trans (vb.mono (small.trans sub))
      have fb := h.keep ab (by decide) (fun _ hit => (Finset.mem_Ico.mp hit).1) (by decide)
      have rankV : v 161=((r+1 : ℕ) : ℤ) := (hdr u.1 rank (by decide)).trans h.base.mat.columns
      have listV : v 214=(lp : ℤ) := (hdr u.1 Layer.list (by decide)).trans ptr
      have oneV : v 45=1 := (hdr u.1 45 (by decide)).trans h.base.literals.2.1
      have atZ : b item.val=((lp+j.val*r : ℕ) : ℤ) := by
        simp [b,os,rank,one,Layer.list,item,aux,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rankV,listV,oneV,jx]
      have packed := src.keep ab (by
        intro k hit; have low := (Finset.mem_Ico.mp hit).1
        have high : 257<k := by dsimp [pointAt,joinedAt] at safe; omega
        exact Finset.notMem_union.mpr ⟨fun x => by have g := (show foldRegs⊆Face.bankArea by decide) x; simp [Face.bankArea] at g; omega,
          fun x => by have z := (Finset.mem_Ico.mp x).2; change k<pointAt tb (r+1) n at z; omega⟩)
      have atI := (hdr ab index (by decide)).trans idx
      have cashB := u.2.2.2.keep vb (by decide) (by decide)
      have prep : TableInput B (S j.val).out p s tb dp b :=
        ⟨fb.base.mat,fun x y => (fb.base.data.before x y).trans_le (Nat.le_add_right ..),
          by rw [u.2.2.1]; rfl,u.2.1.keep vb (by decide),fb.table,u.2.2.1 ▸ fb.slots,fb.joinedPtr,fb.wb,fb.base.literals⟩
      obtain ⟨_,exec⟩ := kernel j
      have sup (f : Fin L.length → ℕ) := Finset.le_sup (s := Finset.univ) (f := f) (Finset.mem_univ j)
      have top : T ≤ win.hi := fit'.1
      have wide : X ≤ (win.env 0).width := fit'.2
      obtain ⟨c,k,insert,fee,_⟩ := exec win
        ⟨(sup (fun j => (items j).top)).trans ((le_max_right 257 K.top).trans top),
          (sup (fun j => (items j).width)).trans ((by omega : K.width≤X).trans wide)⟩ b ⟨prep,atZ,atI,packed j,cashB⟩
      obtain ⟨c',ref,bc,out,paid⟩ := insert_path prep L[j] atZ atI (packed j)
        (Or.inr (Or.inr (by change dp+(r+1)≤lp+j.val*r; change dp+(r+1)≤lp at safe; omega))) _ _ cashB
      obtain rfl : c=c' := ref.memory insert
      have incl := write_sub B (S j.val).out (Layer.joinedVector L[j] i) tb
      rw [u.2.2.1] at incl
      have vc := (vb.mono small).trans (bc.mono incl)
      have jW := (Nat.size_le_size j.isLt.le).trans ((by omega : L.length.size≤X).trans wide)
      have rW := (Nat.size_le_size (Nat.le_succ r)).trans ((by omega : (r+1).size≤X).trans wide)
      have aW (q : ℕ) (hq : q≤lp+L.length*r) : addressBits q ≤ (win.env 0).width :=
        (Nat.size_le_size hq).trans ((by omega : (lp+L.length*r).size≤X).trans wide)
      have safeOps : safeBlock win os v := by
        have rankW : bits ((r:ℤ)+1) ≤ (win.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using
          (show bits ((r+1:ℕ):ℤ) ≤ (win.env 0).width from (by omega : (r+1).size≤X).trans wide)
        have product : bits ((j.val:ℤ)*r) ≤ (win.env 0).width := by
          simpa only [Nat.cast_mul] using (show bits ((j.val*r:ℕ):ℤ) ≤ _ from
            aW _ ((Nat.mul_le_mul_right r j.isLt.le).trans (Nat.le_add_left ..)))
        simp [os,rank,one,Layer.list,item,aux,safeBlock,safeOp,Op.instruction,Named.Op.lower,bank,Op.eval,memoryAddresses,operands,
          Finsupp.update_apply,rankV,listV,oneV,jx,rankW,product,show bits (1:ℤ) ≤ _ from (by omega : 1≤X).trans wide,
          show addressBits r ≤ _ from rW,show addressBits j.val ≤ _ from jW,aW lp (Nat.le_add_right ..)] <;> omega
      refine ⟨_,_,(Steps.block os safeOps).seq (insert.seq (Steps.skip _ _)),?_,vc,u.1.trans (vc.mono sub),
        by simpa only [S,insertPrefix_next,Bind.bind] using out,by simpa only [S,insertPrefix_next,Bind.bind,same_size] using u.2.2.1,
        by simpa only [S,insertPrefix_next,Bind.bind] using paid⟩
      change 3+(k+0) ≤ 3+K.steps
      have cost : k≤K.steps := fee.trans (sup (fun j => (items j).steps))
      omega)
  obtain ⟨b,k,st,fee,_,out⟩ := step w fit a ⟨⟨SameOutside.refl _ _,tab,cap,cash⟩,len,h.base.literals.1,h.base.literals.2.1⟩
  let result := L.foldlM (C5.layerInsert B i) A
  have last : S L.length=⟨result.out,ops+result.localOps,result.calls,max pk result.peak⟩ := by
    dsimp only [S,insertPrefix]; rw [List.take_length,Face.fold_run]; rfl
  exact ⟨b,k,st,fee,out.1,by simpa only [last] using out.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
