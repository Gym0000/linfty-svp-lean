import LinftySVP.Layered.Impl.Preprocess.Basis
import LinftySVP.Layered.Impl.Preprocess.Page
import LinftySVP.Layered.Impl.Preprocess.Frame

/-! Pack the C5 child and park the parent packet below its frozen child window. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Preprocess

open Algorithm Structured Model Kit

private def probeOps : Ops := [.store 0 8,.add 16 0 8,.add 16 16 9,.store 1 16]

private def restoreParent : Ops :=
  [.store 0 11,.add 27 0 11,.add 27 27 9,.add 7 27 26]
private def parkParent : Ops := [.store 27 7,.sub 28 7 9,.store 28 0]
private def stageChild : Ops :=
  [.sub 32 8 9,.store 7 32,.add 31 7 9,.add 28 31 32,.store 1 28,.add 30 15 5,.const 8 0]

private def stageCode : Text := .seq (block restoreParent) (.seq (block parkParent) (block stageChild))
private def stageMemory (m : Memory) : Memory := evalBlock stageChild (evalBlock parkParent (evalBlock restoreParent m))

def prepare : Text := .seq (block probeOps) (.seq Gamma.InputSize.code (.seq computePage (.seq stageCode copyWords)))

private theorem probe_run (x : Call) {m : Memory}
    (p : PacketData x.w x.request.payload m) (h : HeaderData x m) (pos : 0 < x.ell) :
    let u := evalBlock probeOps m
    Steps x.w (block probeOps) m u 4 ∧
      SameOutside {16,257,x.w.ptr} m u ∧
      PacketData x.w (Gamma.inputWords x.a.B x.ell.num.toNat) u := by
  let n := x.a.n
  let ptr := x.w.ptr
  let k := x.matrixLen+1
  have above : 257 < ptr := x.w.above
  have room : ptr+x.request.payload.length+1 ≤ x.w.hi := p.room
  have bound := x.total_length
  have nlen : (Gamma.inputWords x.a.B x.ell.num.toNat).length = k := by
    simp [Gamma.inputWords,x.matrix_length,k]
  have p0 : m 0 = (ptr : ℤ) := p.base
  have p1 := p.brkReg
  have plen : m 8 = (k : ℤ) := h.probeLen
  have c1 := h.one
  have word : (x.ell.num.toNat : ℤ) = x.ell.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr pos.le)
  obtain ⟨orig,scale,_⟩ := x.payload_reads (read_packet p)
  have bn : m (ptr+1+x.matrixLen) = x.ell.num := (read_cons.mp scale).1
  have origData : Read m (ptr+1) (Gamma.inputWords x.a.B x.ell.num.toNat) := by
    apply read_append.mpr
    refine ⟨orig,?_⟩
    rw [x.matrix_length]
    exact read_cons.mpr ⟨bn.trans word.symm,fun i hi => by simp at hi⟩
  have one : bits 1 ≤ (x.w.env 0).width := addrWord x.w (a := 1) (by omega)
  have pW : addressBits ptr ≤ (x.w.env 0).width := addrWord x.w (by omega : ptr ≤ x.w.hi)
  have kW : addressBits k ≤ (x.w.env 0).width := addrWord x.w (by dsimp [k]; omega : k ≤ x.w.hi)
  have wpk : addressBits (ptr+k) ≤ (x.w.env 0).width := addrWord x.w (by dsimp [k]; omega)
  have endw : addressBits (ptr+k+1) ≤ (x.w.env 0).width := addrWord x.w (by dsimp [k]; omega)
  have brw : bits 257 ≤ (x.w.env 0).width := addrWord x.w (a := 257) (by omega)
  have plus (i j : ℕ) : (i : ℤ)+(j : ℤ)=((i+j : ℕ) : ℤ) := (Int.natCast_add ..).symm
  have pEnd : ((ptr+k : ℕ) : ℤ)+1 = ((ptr+k+1 : ℕ) : ℤ) := by omega
  have ne (i : ℕ) (hi : i ≤ 257) : i ≠ ptr := by omega
  have ne' (i : ℕ) (hi : i ≤ 257) : ptr ≠ i := by omega
  have safe : safeBlock x.w probeOps m := by
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,probeOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,p0,p1,plen,c1,plus,pEnd,ne,one,pW,kW,wpk,endw,brw] <;> omega
  have written : writesIn {16,257,ptr} probeOps m := by
    simp [probeOps,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,p0,p1,
      ne 1 (by decide)]
  let u := evalBlock probeOps m
  have frame : SameOutside {16,257,ptr} m u := evalBlock_frame written
  refine ⟨Steps.block _ safe,frame,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (frame 0 (by simp; omega)).trans p0
  · exact (frame 1 (by simp; omega)).trans p1
  · exact (frame 2 (by simp; omega)).trans p.top
  · rw [nlen]
    change u 257 = ((ptr+k+1 : ℕ) : ℤ)
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,u,probeOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      p0,p1,plen,c1,plus,pEnd,ne]
  · rw [nlen]; dsimp [k]; omega
  · rw [nlen]
    change u ptr = (k : ℤ)
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,u,probeOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      p0,p1,plen,ne,ne']
  · exact origData.congr (fun i _ => frame _ (by simp; omega))

private theorem restore_run {w : Window} {m : Memory} {p len page s c : ℕ}
    (above : 257 < p) (sp : p+len+1=s) (cp : s+page=c) (cap : c < w.hi)
    (base : m 0 = p) (size : m 11 = len) (pg : m 26 = page) (one : m 9 = 1) :
    let u := evalBlock restoreParent m
    Steps w (block restoreParent) m u 4 ∧ SameOutside {7,27,p} m u ∧
      u p = len ∧ u 27 = s ∧ u 7 = c := by
  have word (i : ℕ) (hi : i≤w.hi) : addressBits i ≤ (w.env 0).width := addrWord w hi
  have wl := word len (by omega)
  have wInit := word (p+len) (by omega)
  have ws := word s (by omega)
  have wpg := word page (by omega)
  have oneW : bits 1 ≤ (w.env 0).width := word 1 (by omega)
  have a1 : (p : ℤ)+(len : ℤ) = ((p+len : ℕ) : ℤ) := (Int.natCast_add ..).symm
  have a2 : ((p+len : ℕ) : ℤ)+1 = (s : ℤ) := by omega
  have a3 : (s : ℤ)+(page : ℤ) = (c : ℤ) := by exact_mod_cast cp
  have low (i : ℕ) (h : i≤257) : i≠p := by omega
  have high (i : ℕ) (h : i≤257) : p≠i := by omega
  have safe : safeBlock w restoreParent m := by
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,restoreParent,safeBlock,safeOp,Named.Op.lower,
      bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,base,size,pg,one,
      a1,a2,low,(word p (by omega)),wl,wInit,ws,wpg,oneW] <;> omega
  have written : writesIn {7,27,p} restoreParent m := by
    simp [restoreParent,writesIn,Named.Op.lower,bank,Op.writeAddress,base]
  refine ⟨Steps.block _ safe,evalBlock_frame written,?_,?_,?_⟩
  all_goals
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,restoreParent,evalBlock,Named.Op.lower,bank,
      Op.eval,Finsupp.update_apply,base,size,pg,one,low,high,a1,a2,a3]

private theorem park_run {w : Window} {m : Memory} {p s c : ℕ}
    (above : 257 < p) (sp : p<s) (order : s+2≤c) (cap : c<w.hi)
    (base : m 0 = p) (saved : m 27 = s) (child : m 7 = c) (one : m 9 = 1) :
    let u := evalBlock parkParent m
    Steps w (block parkParent) m u 3 ∧ SameOutside {28,s,c-1} m u ∧
      u s = c ∧ u (c-1) = p := by
  let d := c-1
  have word (i : ℕ) (hi : i≤w.hi) : addressBits i ≤ (w.env 0).width := addrWord w hi
  have wp := word p (by omega)
  have ws := word s (by omega)
  have wc := word c (by omega)
  have wd := word d (by dsimp [d]; omega)
  have w1 : bits 1 ≤ (w.env 0).width := word 1 (by omega)
  have sub : (c : ℤ)-1 = (d : ℤ) := by dsimp [d]; omega
  have far (i : ℕ) (hi : i≤257) : i≠s := by omega
  have hfar (i : ℕ) (hi : i≤257) : i≠d := by dsimp [d]; omega
  have low : s≠d := by dsimp [d]; omega
  have safe : safeBlock w parkParent m := by
    simp (disch := omega) [parkParent,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,base,saved,child,one,sub,far,wp,ws,wc,wd,w1]
    <;> (dsimp [d] at *; omega)
  have written : writesIn {28,s,d} parkParent m := by
    simp (disch := omega) [parkParent,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,
      Finsupp.update_apply,saved,child,one,sub,far]
  refine ⟨Steps.block _ safe,evalBlock_frame written,?_,?_⟩
  · simp (disch := omega) [parkParent,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      base,saved,child,one,sub,far,low,show s ≠ 28 by omega]
  · change evalBlock parkParent m d = (p : ℤ)
    simp (disch := omega) [parkParent,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      base,saved,child,one,sub,far,hfar]

private theorem stage_child_run {w : Window} {m : Memory} {c k b dim : ℕ}
    (bankRoom : 257 < c) (cap : c+1+k≤w.hi) (basisRoom : b+dim≤w.hi)
    (child : m 7 = c) (one : m 9 = 1) (probe : m 8 = (k+1 : ℕ))
    (br : m 1 = 257) (basis : m 15 = b) (n : m 5 = dim) :
    let u := evalBlock stageChild m
    Steps w (block stageChild) m u 7 ∧ SameOutside {8,28,30,31,32,257,c} m u ∧
      Cursor u (b+dim) (c+1) k ∧ u 8 = 0 ∧ u c = k ∧ u 257 = (c+1+k : ℕ) := by
  have word (i : ℕ) (hi : i≤w.hi) : addressBits i ≤ (w.env 0).width := addrWord w hi
  have wc1 := word (c+1) (by omega)
  have wEnd := word (c+1+k) cap
  have wk := word k (by omega)
  have wk1 := word (k+1) (by omega)
  have wb := word b (by omega)
  have wdim := word dim (by omega)
  have w0 : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits 1 ≤ (w.env 0).width := word 1 (by omega)
  have wr : bits 257 ≤ (w.env 0).width := word 257 (by omega)
  have sub : ((k+1 : ℕ) : ℤ)-1 = (k : ℤ) := by omega
  have a1 : (c : ℤ)+1 = ((c+1 : ℕ) : ℤ) := by omega
  have a2 : ((c+1 : ℕ) : ℤ)+(k : ℤ) = ((c+1+k : ℕ) : ℤ) := (Int.natCast_add ..).symm
  have lo (i : ℕ) (h : i≤257) : i≠c := by omega
  have hi (i : ℕ) (h : i≤257) : c≠i := by omega
  have safe : safeBlock w stageChild m := by
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,stageChild,safeBlock,safeOp,Named.Op.lower,
      bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,child,one,probe,br,
      basis,n,sub,a1,a2,lo,(word c (by omega)),wc1,wEnd,wk,wk1,wb,wdim,w0,w1,wr] <;> omega
  have written : writesIn {8,28,30,31,32,257,c} stageChild m := by
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,stageChild,writesIn,Named.Op.lower,bank,
      Op.writeAddress,Op.eval,Finsupp.update_apply,child,br,lo]
  refine ⟨Steps.block _ safe,evalBlock_frame written,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,stageChild,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,child,one,probe,br,basis,n,sub,a1,a2,(Int.natCast_add ..).symm,lo,hi]

private structure CopyHeader (x : Call) (m : Memory) : Prop where
  parent : m 0 = x.w.ptr
  brkReg : m 1 = 257
  top : m 2 = x.w.hi
  child : m 7 = x.child.ptr
  zero : m 8 = 0
  saved : m x.spill = x.child.ptr
  backlink : m (x.child.ptr-1) = x.w.ptr
  head : m x.child.ptr = x.matrixLen
  brk : m 257 = ((x.child.ptr+1+x.matrixLen : ℕ) : ℤ)
  data : Read m x.w.ptr ((x.request.payload.length : ℤ)::x.request.payload)

private theorem copied_packet (c : Window) {m : Memory} {xs : List ℤ}
    (br : m 1 = 257) (top : m 2 = c.hi) (brk : m 257 = ((c.ptr+1+xs.length : ℕ) : ℤ))
    (room : c.ptr+1+xs.length≤c.hi) (head : m c.ptr = xs.length)
    (data : Read m (c.ptr+1) xs) : PacketData c xs (m.update 0 c.ptr) := by
  have above := c.above
  refine ⟨?_,?_,?_,?_,by omega,?_,?_⟩
  · simp only [Finsupp.update_apply,ite_true]
  · rw [Finsupp.update_apply,ite_eq_right (by decide : (1:ℕ) ≠ 0)]
    exact br
  · rw [Finsupp.update_apply,ite_eq_right (by decide : (2:ℕ) ≠ 0)]
    exact top
  · rw [Finsupp.update_apply,ite_eq_right (by decide : (257:ℕ) ≠ 0)]
    exact brk.trans (congrArg (fun i : ℕ => (i : ℤ)) (by omega))
  · rw [Finsupp.update_apply,ite_eq_right (by omega)]
    exact head
  · intro i hi
    rw [Finsupp.update_apply,ite_eq_right (by omega)]
    exact data i hi

private theorem copied_layout (w c : Window) (xs ys : List ℤ) (spill : ℕ)
    {u v : Memory} (split : w.ptr+xs.length+1=spill) (space : spill+2≤c.ptr)
    (cap : c.ptr+1+ys.length≤c.hi)
    (up : u 0 = w.ptr) (reg1 : u 1 = 257) (top : u 2 = c.hi) (ptr : u 7 = c.ptr) (zero : u 8 = 0)
    (save : u spill = c.ptr) (back : u (c.ptr-1) = w.ptr) (head : u c.ptr = ys.length)
    (brk : u 257 = ((c.ptr+1+ys.length : ℕ) : ℤ))
    (data : Read u w.ptr ((xs.length : ℤ)::xs))
    (keep : SameOutside (copyCells (c.ptr+1) ys.length) u v) (copied : Read v (c.ptr+1) ys) :
    v 0 = w.ptr ∧ v 7 = c.ptr ∧ v 8 = 0 ∧ Read v w.ptr ((xs.length : ℤ)::xs) ∧
      v spill = c.ptr ∧ v (c.ptr-1) = w.ptr ∧ PacketData c ys (v.update 0 c.ptr) := by
  have above := w.above
  have cells (i : ℕ) (lo : 257 < i) (hi : i ≤ c.ptr) : v i = u i := keep i (by
    simp [copyCells,copyRegs,cellRange,show ctl = 256 from rfl]; omega)
  have reg (i : ℕ) (hi : i ≤ 8 ∨ i = 257) : v i = u i := keep i (by
    simp [copyCells,copyRegs,cellRange,show ctl = 256 from rfl]; omega)
  have pack := copied_packet c ((reg 1 (by omega)).trans reg1) ((reg 2 (by omega)).trans top)
    ((reg 257 (by omega)).trans brk) cap ((cells c.ptr (by omega) le_rfl).trans head) copied
  exact ⟨(reg 0 (by omega)).trans up,(reg 7 (by omega)).trans ptr,(reg 8 (by omega)).trans zero,
    data.congr (fun i hi => cells _ (by omega) (by simp only [List.length_cons] at hi; omega)),
    (cells spill (by omega) (by omega)).trans save,
    (cells (c.ptr-1) (by omega) (by omega)).trans back,pack⟩

private theorem after_copy (x : Call) {u v : Memory} (fits : x.Fits) (h : CopyHeader x u)
    (keep : SameOutside (copyCells (x.child.ptr+1) x.matrixLen) u v)
    (result : Read v (x.child.ptr+1) (wordsB x.g.basis)) :
    StagingData x v := by
  have len := x.matrix_length x.g.basis
  have space := (x.space fits).2.1
  have cap : x.child.ptr+1+(wordsB x.g.basis).length ≤ x.child.hi := by
    rw [len,x.child_hi]
    exact (x.space fits).2.2
  have top : u 2 = x.child.hi := by rw [x.child_hi]; exact h.top
  have keeps : SameOutside (copyCells (x.child.ptr+1) (wordsB x.g.basis).length) u v := by rw [len]; exact keep
  obtain ⟨base,ptr,zero,data,save,back,pkt⟩ := copied_layout x.w x.child x.request.payload
    (wordsB x.g.basis) x.spill rfl space cap h.parent h.brkReg top h.child h.zero h.saved h.backlink
    (by (rw [len]; exact h.head)) (by (rw [len]; exact h.brk)) h.data keeps result
  exact ⟨base,ptr,zero,data,save,back,pkt⟩

private def stageCells (x : Call) :=
  footprint x.w

private theorem stage_ops_run (x : Call) {m : Memory} (fits : x.Fits)
    (p : PacketData x.w (Gamma.inputWords x.a.B x.ell.num.toNat) m)
    (h : HeaderData x m) (data : Read m (x.w.ptr+1) x.request.payload)
    (pg : m 26 = (page x.a.n x.a.S : ℤ)) :
    let u := stageMemory m
    Steps x.w stageCode m u 14 ∧ SameOutside (stageCells x) m u ∧
      Cursor u x.basisPtr (x.child.ptr+1) x.matrixLen ∧
      (∀ v, SameOutside (copyCells (x.child.ptr+1) x.matrixLen) u v →
        Read v (x.child.ptr+1) (wordsB x.g.basis) → StagingData x v) ∧
      Read u x.basisPtr (wordsB x.g.basis) := by
  let z := x.w.ptr
  let k := x.matrixLen
  let len := x.request.payload.length
  let c := x.child.ptr
  let s := x.spill
  let d := c-1
  let b := x.basisPtr
  have sc : s+2 ≤ c := (x.space fits).2.1
  have ch : c+1+k ≤ x.w.hi := (x.space fits).2.2
  have sp : z+len+1=s := rfl
  have se : b+k=s := x.spill_end
  have loc : s+page x.a.n x.a.S=c := x.child_ptr.symm
  have gain : x.gammaPtr+1+x.a.n=b := rfl
  have zlow : 257 < z := x.w.above
  have bl : z+1 ≤ b := by unfold b Call.basisPtr Call.gammaPtr Call.ellPtr z; omega
  let t := evalBlock restoreParent m
  obtain ⟨restore,fr₁,outLen,saved,ptr⟩ := restore_run (w := x.w) zlow sp loc (by omega)
    p.base h.len pg h.one
  have tp : t 0 = z := (fr₁ 0 (by simp; omega)).trans p.base
  have t1 := (fr₁ 9 (by simp; omega)).trans h.one
  let v := evalBlock parkParent t
  obtain ⟨park,fr₂,save,link⟩ := park_run (w := x.w) zlow (by omega) sc (by omega) tp saved ptr t1
  have keep (i : ℕ) (hi : i≤257) (b₁ : i≠7) (b₂ : i≠27) (b₃ : i≠28) : v i = m i :=
    (fr₂ i (by simp [b₃,d]; omega)).trans (fr₁ i (by simp [b₁,b₂]; omega))
  have ptr' := (fr₂ 7 (by simp [d]; omega)).trans ptr
  have basisRoom : x.gammaPtr+1+x.a.n≤x.w.hi := by rw [gain]; omega
  let u := stageMemory m
  obtain ⟨stage,fr₃,cur,zero,headChild,ub⟩ := stage_child_run (w := x.w) (by omega) ch basisRoom
    ptr' ((keep 9 (by decide) (by decide) (by decide) (by decide)).trans h.one)
    ((keep 8 (by decide) (by decide) (by decide) (by decide)).trans h.probeLen)
    ((keep 1 (by decide) (by decide) (by decide) (by decide)).trans p.brkReg)
    ((keep 15 (by decide) (by decide) (by decide) (by decide)).trans h.digits)
    ((keep 5 (by decide) (by decide) (by decide) (by decide)).trans h.dim)
  let touches := scanRegs ∪ ({257,z,s,d,c} : Finset ℕ)
  have out₁ : ({7,27,z} : Finset ℕ) ⊆ touches := by intro i h; simp [touches,scanRegs] at h ⊢; omega
  have out₂ : ({28,s,d} : Finset ℕ) ⊆ touches := by intro i h; simp [touches,scanRegs] at h ⊢; omega
  have out₃ : ({8,28,30,31,32,257,c} : Finset ℕ) ⊆ touches := by intro i h; simp [touches,scanRegs] at h ⊢; omega
  have smallFrame : SameOutside touches m u := (fr₁.mono out₁).trans ((fr₂.mono out₂).trans (fr₃.mono out₃))
  have allCells (i : ℕ) (lo : z ≤ i) (hi : i≤c) : i ∈ footprint x.w :=
    cell_owned x.w lo (by omega)
  have hd : d<c := by dsimp [d]; omega
  have dynamic : ({257,z,s,d,c} : Finset ℕ) ⊆ footprint x.w := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with h | h | h | h | h
    · rw [h]; exact bank_owned _ (by decide)
    · rw [h]; exact allCells _ le_rfl (by omega)
    · rw [h]; exact allCells _ (by omega) (by omega)
    · rw [h]; exact allCells _ (by dsimp [d]; omega) hd.le
    · rw [h]; exact allCells _ (by omega) le_rfl
  have within : touches ⊆ stageCells x :=
    Finset.union_subset (scan_owned x.w) dynamic
  have dataKeep (i : ℕ) (l : z+1 ≤ i) (r : i < s) : u i = m i := smallFrame i (by
    simp [touches,scanRegs]; dsimp [d]; omega)
  have upar : Read u (z+1) x.request.payload := data.congr (fun i hi => dataKeep _ (by omega) (by omega))
  have up0 := (smallFrame 0 (by simp [touches,scanRegs]; dsimp [d]; omega)).trans p.base
  have up1 := (smallFrame 1 (by simp [touches,scanRegs]; dsimp [d]; omega)).trans p.brkReg
  have up2 := (smallFrame 2 (by simp [touches,scanRegs]; dsimp [d]; omega)).trans p.top
  have h7 := (fr₃ 7 (by simp; omega)).trans ptr'
  have uz := (fr₃ z (by simp; omega)).trans ((fr₂ z (by simp [d]; omega)).trans outLen)
  have us := (fr₃ s (by simp; omega)).trans save
  have ud := (fr₃ d (by simp; dsimp [d]; omega)).trans link
  have h0 := zero
  have cur' : Cursor u b (c+1) k := gain ▸ cur
  have headers : CopyHeader x u := ⟨up0,up1,up2,h7,h0,us,ud,headChild,ub,read_cons.mpr ⟨uz,upar⟩⟩
  exact ⟨restore.seq (park.seq stage),smallFrame.mono within,cur',
    fun _ keep words => after_copy x fits headers keep words,
    (x.gamma_reads (x.payload_reads upar).2.2).2.2⟩

theorem prepare_run (x : Call) {r : Reduction} (avail : callable r x.request x.w)
    {m : Memory} (p : PacketData x.w x.request.payload m) (h : HeaderData x m) (fits : x.Fits) :
    ∃ u k, Steps x.w prepare m u k ∧ k ≤ 20*x.a.S+5*x.a.n+11100+8*x.matrixLen ∧
      SameOutside (footprint x.w) m u ∧ StagingData x u := by
  have ell := scaleGrid_positive x.a.B x.a.valid.1 x.a.valid.2 avail.2.1.1
  let t := evalBlock probeOps m
  obtain ⟨probe,probeFrame,probeData⟩ := probe_run x p h ell
  have cap : x.w.ptr ≤ x.w.hi := (x.space fits).1
  have sw : x.a.S+3 ≤ x.w.width := by
    have e : x.a.S+3 ≤ 100*widthBase x.a^6 := by
      have next : 1 ≤ payloadBits x.a := by unfold payloadBits bootstrapBits; omega
      have top : x.a.S+3 ≤ widthBase x.a := by unfold widthBase; omega
      exact top.trans ((Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_left _ (by decide)))
    exact e.trans fits.2
  have bw : x.a.S+2+1 ≤ (x.w.env 0).width := sw.trans (by simp [Window.env]; omega)
  have tkeep (i : ℕ) (hi : i < 16) : t i = m i := probeFrame i (by
    have := x.w.above
    simp
    omega)
  have h8 : t 8 = (Gamma.inputWords x.a.B x.ell.num.toNat).length := by
    rw [tkeep _ (by decide),h.probeLen]
    simp [Gamma.inputWords,x.matrix_length]
  obtain ⟨v,j,run,charge,fv,vs⟩ := Gamma.InputSize.run (b := x.a.S+2) probeData
    ((tkeep 5 (by decide)).trans h.dim) ((tkeep 9 (by decide)).trans h.one)
    ((tkeep 10 (by decide)).trans h.zero) h8 (le_refl _) (by omega : x.a.S+2 ≤ (x.w.env 0).width)
  have pq : page x.a.n x.a.S ≤ x.w.hi := by
    have fit := fits.1
    change x.w.ptr+x.request.payload.length+1+4*page x.a.n x.a.S ≤ x.w.hi at fit
    omega
  have kv : SameOutside {16,257,x.w.ptr} m t := probeFrame
  have hr (i : ℕ) (hi : i < 16) : v i = m i :=
    (fv i (by have lt := hi; simp [Gamma.InputSize.writes,show ctl = 256 from rfl]; omega)).trans (tkeep i hi)
  obtain ⟨z,l,pagePath,pcost,fz,zp⟩ := computePage_run pq
    ((hr 5 (by decide)).trans h.dim) vs ((hr 9 (by decide)).trans h.one)
    ((hr 10 (by decide)).trans h.zero) ((hr 12 (by decide)).trans h.two)
  have zframe : SameOutside (footprint x.w) m z :=
    ((kv.mono (by
      intro i hi
      simp at hi
      rcases hi with rfl | rfl | rfl
      · exact bank_owned _ (by decide)
      · exact bank_owned _ (by decide)
      · exact cell_owned _ le_rfl (by have := p.room; omega))).trans
      (fv.mono ((by decide : Gamma.InputSize.writes ⊆ scanRegs).trans (scan_owned x.w)))).trans
      (fz.mono ((by decide : pageRegs ⊆ scanRegs).trans (scan_owned x.w)))
  have zs : SameOutside scanRegs t z :=
    (fv.mono (by decide)).trans (fz.mono (by decide))
  have lo : 257 < x.w.ptr := x.w.above
  have zh (i : ℕ) (hi : i < 16) : z i = m i :=
    (fz i (by simp [pageRegs,show ctl = 256 from rfl]; omega)).trans (hr i hi)
  have hd : HeaderData x z :=
    ⟨(zh _ (by decide)).trans h.dim,(zh _ (by decide)).trans h.modulus,
     (zh _ (by decide)).trans h.probeLen,(zh _ (by decide)).trans h.one,
     (zh _ (by decide)).trans h.zero,(zh _ (by decide)).trans h.len,
     (zh _ (by decide)).trans h.two,(zh _ (by decide)).trans h.gamma,(zh _ (by decide)).trans h.digits⟩
  have pdata : Read z (x.w.ptr+1) x.request.payload := (read_packet p).congr (fun i _ => by
    rw [scan_keeps zs (Or.inr (by omega)),probeFrame _ (by simp; omega)])
  let b := stageMemory z
  obtain ⟨stage,same,cursor,out,src⟩ := stage_ops_run x fits (packet_scan probeData zs) hd pdata zp
  have len : (wordsB x.g.basis).length = x.matrixLen := x.matrix_length _
  have se := x.spill_end
  have sc := (x.space fits).2.1
  have ch := (x.space fits).2.2
  have near : 257 < x.basisPtr := by unfold Call.basisPtr Call.gammaPtr Call.ellPtr; omega
  have cur : Cursor b x.basisPtr (x.child.ptr+1) (wordsB x.g.basis).length := len.symm ▸ cursor
  obtain ⟨u,copy,keep,read⟩ := copy_run _ (x.words_width fits.2 (x.basis_bound avail)) cur src
    near (by omega) (by omega) (by omega) (by right; omega)
  have written : copyCells (x.child.ptr+1) (wordsB x.g.basis).length ⊆ footprint x.w := by
    intro i hi
    rcases Finset.mem_union.mp hi with br | cell
    · exact scan_owned x.w ((by decide : copyRegs ⊆ scanRegs) br)
    · obtain ⟨left,right⟩ := Finset.mem_Ico.mp cell
      have s : x.w.ptr≤x.spill := by unfold Call.spill; omega
      exact cell_owned _ (by omega) (by omega)
  refine ⟨u,_,probe.seq ((run.toSteps (charge_le x.w bw)).seq (pagePath.seq (stage.seq copy))),?_,
    zframe.trans (same.trans (keep.mono written)),out u (len ▸ keep) read⟩
  omega

end LinftySVP.Layered.Main.Impl.Preprocess
