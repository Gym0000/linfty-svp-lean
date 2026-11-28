import LinftySVP.Layered.Impl.Build.VectorLayout
import LinftySVP.Layered.Impl.Build.Segments
import LinftySVP.Layered.Impl.Build.VectorBounds

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.RightCore
open Algorithm Structured Model Kit
open Implementation.MatrixParsing (matrixValues matrixValues_length)
open private Candidate.IntegerPreimage.KernelRegs.mk Candidate.IntegerPreimage.KernelRegs.one Candidate.IntegerPreimage.KernelRegs.zero
  Candidate.IntegerPreimage.KernelRegs.square Candidate.IntegerPreimage.KernelRegs.matrix
  Candidate.IntegerPreimage.KernelRegs.keep Candidate.IntegerPreimage.denCells
  Candidate.IntegerPreimage.scaleCells Candidate.IntegerPreimage.scaleScratch
  Candidate.matrix_fraction_val Candidate.matrix_index Candidate.vector_coordinates Candidate.IntegerPreimage.KernelRegs.zero Candidate.IntegerPreimage.KernelRegs.dim Candidate.IntegerPreimage.KernelRegs.matrix Candidate.IntegerPreimage.KernelRegs.vector Candidate.IntegerPreimage.KernelRegs.gram Candidate.IntegerPreimage.KernelRegs.normal Candidate.IntegerPreimage.KernelRegs.adj Candidate.IntegerPreimage.KernelRegs.product
  from LinftySVP.Layered.Impl.Candidate

def frontText : List Text := [block layoutOps,denominatorScan 187 50,denominatorScan 178 40,denominatorScan 160 40,
  block [Controller.copy 186 49],scaleMatrix]

structure ForSolve (x : Ctx) (i D : ℕ) (m : Memory) : Prop where
  headers : Registers x.a.n (area x) m
  dim : m 40 = x.a.n
  saved : m 189 = x.a.n
  den : m 186 = D
  zero : m 149 = 0
  one : m 150 = 1
  two : m 153 = 2
  left : m 178 = x.leftOffset i
  current : m 160 = x.current i
  dest : m 179 = x.rightOffset i

private theorem save_factor {w : Window} {m : Memory} (D : ℕ) (word : bits (D:ℤ) ≤ (w.env 0).width)
    (hi : ctl < w.hi) (zero : m 149 = 0) (arg : m 49 = D) :
    ∃ u, Steps w (block [Controller.copy 186 49]) m u 1 ∧ SameOutside ({186} : Finset ℕ) m u ∧ u 186 = D := by
  let tr : List Merge.Signed.Line := [.add 186 49 149 (D:ℤ) 0]
  have ok : SignedTrace.check w {186} tr (PageTrace.initial m) := by
    simp [tr,SignedTrace.check,SignedTrace.legal,Merge.Signed.Line.dest,PageTrace.initial,arg,zero,
      show bits (0:ℤ)=0 from rfl]
    exact word
  obtain ⟨run,fr,record⟩ := SignedTrace.run hi ok
  have value : evalBlock (tr.map Merge.Signed.Line.op) m 186 = (D:ℤ)+0 := record.1 186
  rw [add_zero] at value
  exact ⟨_,run,fr,value⟩

private theorem pairs_from_words {n} {m : Memory} {p} (c : Vec n) (h : Stored m p (wordsV c)) : Pairs m p (List.ofFn c) :=
  Candidate.vector_coordinates c h

private theorem keep_pairs {m u : Memory} {p xs}
    (h : Pairs m p xs) (keep : ∀ i, p ≤ i → i < p+2*xs.length → u i = m i) : Pairs u p xs := by
  intro i hi
  exact ⟨(keep _ (by omega) (by omega)).trans (h i hi).1,(keep _ (by omega) (by omega)).trans (h i hi).2⟩

theorem front_path {x : Ctx} {i k T : ℕ} {m : Memory} (v c : Vec x.a.n) (live : i ≤ x.k.val)
    (regs : Reloaded x i k m) (base : m 0 = x.w.ptr) (raw : Stored m (x.w.ptr+1) x.payload)
    (current : Stored m (x.current i) (wordsV c)) (sample : Stored m (x.leftOffset i) (wordsV v))
    (mw : ∀ i j, smallPair (x.basis i j) T) (vw : ∀ j, smallPair (v j) T) (cw : ∀ j, smallPair (c j) T)
    (fit : T ≤ payloadBits x.a) :
    let D := commonDen x.basis v c
    ∃ z j, Segments x.w frontText m z j ∧ j ≤ 18+(7*(x.a.n*x.a.n+2*x.a.n)+15)+1+(12*(x.a.n*x.a.n)+6) ∧
      SameOutside (rightWrites x i) m z ∧ ForSolve x i D z ∧
      (∀ a b : Fin x.a.n, z (area x+a.val*x.a.n+b.val) = intMatrix D x.basis a b) ∧
      Coords z (x.leftOffset i) v ∧ Coords z (x.current i) c := by
  let n := x.a.n
  let A := matrixValues x.basis
  let V := List.ofFn v
  let C := List.ofFn c
  let D := commonDen x.basis v c
  have al : A.length = n*n := matrixValues_length _
  have vl : V.length = n := List.length_ofFn
  have cl : C.length = n := List.length_ofFn
  have low := x.base_low
  have above := x.w.above
  have child := x.child.above
  have matrix := matrix_room x
  obtain ⟨bd,cu,l,r,ma,wi,ta,ls,vr⟩ := page_order x i
  have gap := x.vector_room live
  have cap := workspace_room x
  change area x+4*(n*n)+2*n ≤ x.w.hi at cap
  have ar : area x = x.child.ptr+1 := rfl
  have srcLo : x.w.ptr ≤ matrixPtr x := by unfold matrixPtr; omega
  have hw := physical_width x fit
  change Grid.Bounds.budget n T ≤ (x.w.env 0).width at hw
  obtain ⟨hscan,hscale,_,_⟩ := arithmetic_room n T
  have denB := common_bound x.basis v c mw vw cw
  change D ≤ 2^(denBits n T) at denB
  have denWord : bits (D:ℤ) ≤ (x.w.env 0).width :=
    (Nat.size_le_size denB).trans (Nat.size_pow.le.trans (by omega))
  obtain ⟨u,layout,fl,head,two,seed,ap,sv,di⟩ := layout_path regs base
  have bank (j : ℕ) (hj : 149 ≤ j) (h : j < 187 ∨ 190 ≤ j) : u j = m j :=
    fl j (by simp [layoutCells]; omega)
  have hold {p qs} (h : Pairs m p qs) (lo : 257 ≤ p) : Pairs u p qs :=
    keep_pairs h (fun j lj _ => bank j (by omega) (Or.inr (by omega)))
  have ainput := hold (original_matrix raw) (by omega)
  have linput := hold (pairs_from_words v sample) (by omega)
  have rinput := hold (pairs_from_words c current) (by omega)
  have vv (z : Vec n) (wid : ∀ j, smallPair (z j) T) (q) (hq : q ∈ List.ofFn z) : q.den ≤ 2^T := by
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hq; exact (wid t).2
  obtain ⟨u1,j1,u2,j2,u3,j3,d1,d2,d3,pd,f3,factor⟩ := denominator_scans (w := x.w) A V C (matrixPtr x)
    (x.leftOffset i) (x.current i) T (denBits n T) (by omega) (by omega) (by omega) (by rw [al]; omega)
    (by rw [vl]; dsimp [n]; omega) (by rw [cl]; dsimp [n]; omega) ap
    ((bank 178 (by decide) (Or.inl (by decide))).trans regs.left) ((bank 160 (by decide) (Or.inl (by decide))).trans regs.toPagePointers.current)
    (al.symm ▸ Candidate.IntegerPreimage.KernelRegs.square head) (vl.symm ▸ di) (cl.trans vl.symm)
    (Candidate.IntegerPreimage.KernelRegs.one head) (Candidate.IntegerPreimage.KernelRegs.zero head) two seed
    ainput linput rinput (fun q hq => (input_list _ mw q hq).2) (vv v vw) (vv c cw) denB (hscan.trans hw)
  obtain ⟨s,save,fs,d186⟩ := save_factor D denWord (ctl_lt x)
    ((f3 149 (by decide)).trans ((bank 149 (by decide) (Or.inl (by decide))).trans regs.zero)) factor
  have old (j : ℕ) (away : j ≠ 49 ∧ j ≠ 60 ∧ j ≠ 62 ∧ j ≠ 63 ∧ j ≠ 256 ∧ j ≠ 186) : s j = u j :=
    (fs j (by simp; omega)).trans (f3 j (by simp [scans,Candidate.IntegerPreimage.denCells]; omega))
  have d49 : s 49 = D := (fs 49 (by decide)).trans factor
  have ain := keep_pairs ainput (u := s) (fun j lo _ => old j (by omega))
  obtain ⟨z,j,scale,paid,fc,matrixData⟩ := scale_matrix (w := x.w) A (matrixPtr x) (area x) D T (denBits n T)
    ((old 187 (by decide)).trans ap) ((old 43 (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.matrix head))
    (al.symm ▸ (old 50 (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.square head))
    ((old 4 (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.one head))
    ((old 6 (by decide)).trans two) ((old 5 (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.zero head))
    d49 ain (by omega) (by rw [al]; dsimp [n] at *; omega) (by rw [al]; omega) (input_list _ mw) denB (by omega)
  have kept (a : ℕ) (bn : a < 60 ∨ 65 < a) (ctl : a ≠ 256) (earlier : a < x.child.ptr+1) :=
    fc a (by simp only [matrixWrites,Candidate.IntegerPreimage.scaleCells,Candidate.IntegerPreimage.scaleScratch,ar,
      Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton]; omega)
  have hk (j : ℕ) (h : j≤50) (ne : j≠49) : z j = u j :=
    (kept j (by omega) (by omega) (by omega)).trans (old j (by omega))
  have header : Registers n (area x) z := Candidate.IntegerPreimage.KernelRegs.mk
    ((hk 4 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.one head))
    ((hk 5 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.zero head))
    ((hk 7 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.dim head))
    ((hk 43 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.matrix head))
    ((hk 44 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.vector head))
    ((hk 45 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.gram head))
    ((hk 46 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.normal head))
    ((hk 47 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.adj head))
    ((hk 48 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.product head))
    ((hk 50 (by decide) (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.square head))
  have zr (j : ℕ) (h : j ∈ ({149,150,153,160,178,179} : Finset ℕ)) : z j = m j := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    exact (kept _ (by omega) (by omega) (by omega)).trans ((old j (by omega)).trans (bank j (by omega) (Or.inl (by omega))))
  have below (j : ℕ) (lo : 257 ≤ j) (hi : j < x.child.ptr) :=
    (kept j (by omega) (by omega) (by omega)).trans ((old j (by omega)).trans (bank j (by omega) (Or.inr (by omega))))
  have now := fun (p : ℕ) (q : Vec n) (g : Stored m p (wordsV q)) (lo : 257 ≤ p) (hi : p+2*n ≤ x.child.ptr) =>
    coordsOfStored q (g.keep (u := z) (fun a al ah => below a (by omega) (by rw [vector_length] at ah; omega)))
  have effects : SameOutside (rightWrites x i) m z := by
    apply (fl.mono ?_).trans ((f3.mono ?_).trans ((fs.mono ?_).trans (fc.mono ?_)))
    all_goals intro a ha
    all_goals simp only [layoutCells,scans,Candidate.IntegerPreimage.denCells,matrixWrites,Candidate.IntegerPreimage.scaleCells,
      Candidate.IntegerPreimage.scaleScratch,rightWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,al,ar] at ha ⊢
    all_goals omega
  refine ⟨z,_,.cons layout (.cons d1 (.cons d2 (.cons d3 (.cons save (.cons scale (.nil z)))))),?_,effects,
    ⟨header,(kept 40 (by decide) (by decide) (by omega)).trans ((old 40 (by decide)).trans di),
      (kept 189 (by decide) (by decide) (by omega)).trans ((old 189 (by decide)).trans sv),
      (kept 186 (by decide) (by decide) (by omega)).trans d186,(zr 149 (by decide)).trans regs.zero,
      (zr 150 (by decide)).trans regs.one,(zr 153 (by decide)).trans regs.two,(zr 178 (by decide)).trans regs.left,
      (zr 160 (by decide)).trans regs.toPagePointers.current,(zr 179 (by decide)).trans regs.right⟩,?_,
      now _ v sample (by omega) (by dsimp [n]; omega),now _ c current (by omega) (by dsimp [n]; omega)⟩
  · rw [al,vl,cl] at pd; rw [al] at paid; change _ ≤ 18+(7*(n*n+2*n)+15)+1+(12*(n*n)+6); omega
  · intro l j
    have h := matrixData (l.val*n+j.val) (by simp only [List.length_map,al]; exact Candidate.matrix_index l j)
    rw [List.getElem_map,Candidate.matrix_fraction_val] at h
    change z (area x+(l.val*n+j.val)) = clearedWord D (x.basis l j) at h
    exact (congrArg (fun p : ℕ => z p) (Nat.add_assoc (area x) (l.val*n) j.val)).trans h

end LinftySVP.Layered.Main.Impl.Build.RightCore
