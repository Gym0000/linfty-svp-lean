import LinftySVP.Layered.Impl.Build.NodeEntry
import LinftySVP.Layered.Impl.Build.Frame

/-! The initial register plan and the immutable root directory are computed from the
packet length, actual level word, original binary input size and physical page stride. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Compose
open Merge.Words
open private Controller.rootRead Controller.rootSave from LinftySVP.Layered.Impl.Build.NodeEntry

theorem vector_length {n : ℕ} (v : Vec n) : (wordsV v).length = 2*n := by
  simp [wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,Nat.mul_comm]

theorem Ctx.original_length (x : Ctx) : x.payload.length = x.common.length+1+2*x.a.n := by
  rw [x.payload_eq]; simp [vector_length]; omega

theorem Ctx.level_word (x : Ctx) {m : Memory} (h : PacketData x.w x.payload m) :
    m (x.w.ptr+x.common.length+1) = x.k.val := by
  have read := h.word
  rw [x.payload_eq,List.append_assoc] at read
  have hit := read x.common.length (by simp)
  rw [List.getElem_append_right (le_refl _)] at hit
  simpa [Nat.add_assoc,Nat.add_comm 1 x.common.length] using hit

theorem depth_in_window (x : Ctx) : treeDepth x.a.n ≤ x.w.hi := by
  let X := x.a.n+x.a.S+2
  have pos : 2 ≤ X := by unfold X; omega
  have d : treeDepth x.a.n ≤ 304*X^6 := by
    rw [treeDepth_eq]; exact (computedDepth_le_searchBound _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold X; omega) 6))
  have pad : X^2048 ≤ x.stride := (Nat.le_add_left ..).trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < (3:ℕ)^x.a.n))
  have up : 304*X^6 ≤ X^15 := by
    rw [show 15=9+6 by decide,pow_add]
    exact Nat.mul_le_mul_right _ ((by decide : 304 ≤ 2^9).trans (Nat.pow_le_pow_left pos 9))
  exact (((d.trans up).trans (Nat.pow_le_pow_right (by omega : 0 < X) (by decide))).trans pad).trans
    (by have := x.child_room; omega)

structure RootRegs (x : Ctx) (m : Memory) : Prop where
  zero : m 149 = 0
  one : m 150 = 1
  base : m 151 = x.base
  stride : m 152 = x.stride
  two : m 153 = 2
  vec : m 154 = (2*x.a.n : ℕ)
  prefixLength : m 156 = x.common.length
  level : m 158 = x.k.val
  child : m 159 = x.child.ptr
  active : m 164 = x.base
  original : m 171 = (x.w.ptr+1 : ℕ)
  offset : m 172 = (x.w.ptr+x.common.length+2 : ℕ)
  depth : m 177 = treeDepth x.a.n
  cursor : m 170 = x.base
  dim : m 40 = x.a.n

private theorem root_regs {w : Window} {m : Memory} (len common n k pg depth : ℕ)
    (eqn : len = common+1+2*n) (base : m 0 = w.ptr) (br : m 1 = 257)
    (original : m w.ptr = len) (bval : m 257 = (w.ptr+len+1 : ℕ)) (dim : m 40 = n)
    (first : m 64 = (w.ptr+len+1+pg : ℕ)) (absDepth : m 27 = depth)
    (level : m (w.ptr+common+1) = k) (dh : depth ≤ w.hi) (kh : k+1 ≤ w.hi)
    (room : w.ptr+len+1+(k+1)*pg ≤ w.hi) (pagePos : 0 < pg) :
    let b := w.ptr+len+1
    let child := b+(k+1)*pg
    let z := evalBlock Controller.rootSave (evalBlock Controller.rootRead m)
    Steps w Controller.rootLayout m z 19 ∧ SameOutside (Finset.Ico 149 178) m z ∧
      z 149 = 0 ∧ z 150 = 1 ∧ z 151 = b ∧ z 152 = pg ∧ z 153 = 2 ∧ z 154 = (2*n : ℕ) ∧
      z 156 = common ∧ z 158 = k ∧ z 159 = child ∧ z 164 = b ∧ z 171 = (w.ptr+1 : ℕ) ∧
      z 172 = (w.ptr+common+2 : ℕ) ∧ z 177 = depth ∧ z 170 = b ∧ z 40 = n := by
  let b := w.ptr+len+1
  let c := b+(k+1)*pg
  let atK := w.ptr+common+1
  have above := w.above
  have small : pg ≤ (k+1)*pg := Nat.le_mul_of_pos_left _ (by omega)
  have hi : ctl < w.hi := by change 256 < _; omega
  let firstOps : List Instruction := [.lit 149 0,.lit 150 1,.lit 153 2,.load 151 1 257 b,
    .sub 152 64 151 (b+pg) b,.mul 154 40 153 n 2,.load 155 0 w.ptr len,
    .sub 156 155 154 len (2*n),.add 157 0 156 w.ptr (common+1),.load 158 157 atK k]
  let lastOps : List Instruction := [.sub 156 156 150 (common+1) 1,.add 159 158 150 k 1,.mul 159 159 152 (k+1) pg,
    .add 159 151 159 b ((k+1)*pg),.add 164 151 149 b 0,.add 171 0 150 w.ptr 1,
    .add 172 157 150 atK 1,.add 177 27 149 depth 0,.add 170 151 149 b 0]
  have mul : n*2 = 2*n := Nat.mul_comm .. 
  have sub : len-2*n = common+1 := by omega
  have add : w.ptr+(common+1) = atK := by unfold atK; omega
  have okA : Merge.Words.valid w (Finset.Ico 149 159) firstOps m := by
    dsimp only [firstOps,b,atK]
    have wp (j : ℕ) (le : j ≤ 170) : w.ptr ≠ j := by omega
    have kslot (j : ℕ) (le : j ≤ 170) : w.ptr+common+1 ≠ j := by omega
    simp (disch := decide) [Merge.Words.valid,Instruction.legal,Instruction.put,Instruction.dest,Instruction.value,
      Finsupp.update_apply,mul,sub,(by omega),base,original,bval,dim,first,level,br,wp,kslot]
    all_goals (repeat' apply And.intro) <;> first | assumption | omega
  obtain ⟨sa,fa,ea⟩ := Merge.Words.trace hi okA
  let u := evalBlock Controller.rootRead m
  change u = _ at ea
  have vals : u 149 = 0 ∧ u 150 = 1 ∧ u 151 = b ∧ u 152 = pg ∧ u 153 = 2 ∧
      u 154 = (2*n : ℕ) ∧ u 156 = (common+1 : ℕ) ∧ u 157 = atK ∧ u 158 = k := by
    rw [ea]
    simp [firstOps,replay,Instruction.put,Instruction.value,Instruction.dest,Finsupp.update_apply,b,atK,mul,sub,Nat.add_assoc]
  obtain ⟨z0,z1,bb,step,z2,vec,cc,src,kk⟩ := vals
  have fA : SameOutside (Finset.Ico 149 159) m u := evalBlock_frame fa
  have keep0 := (fA 0 (by decide)).trans base
  have keep27 := (fA 27 (by decide)).trans absDepth
  have keep40 := (fA 40 (by decide)).trans dim
  have bh : b+(k+1)*pg ≤ w.hi := room
  have aSmall : atK ≤ w.hi := by dsimp [atK]; omega
  have okB : Merge.Words.valid w ({156,159,164,170,171,172,177} : Finset ℕ) lastOps u := by
    dsimp only [lastOps]
    simp [Merge.Words.valid,Instruction.legal,Instruction.put,Instruction.dest,Instruction.value,
      Finsupp.update_apply,z0,z1,bb,step,cc,src,kk,keep0,keep27] <;> (repeat' apply And.intro) <;> omega
  obtain ⟨sb,fb,eb⟩ := Merge.Words.trace hi okB
  let z := evalBlock Controller.rootSave u
  change z = _ at eb
  have fB : SameOutside ({156,159,164,170,171,172,177} : Finset ℕ) u z := evalBlock_frame fb
  have done : z 156 = common ∧ z 159 = c ∧ z 164 = b ∧ z 171 = (w.ptr+1 : ℕ) ∧
      z 172 = (atK+1 : ℕ) ∧ z 177 = depth ∧ z 170 = b := by
    rw [eb]
    simp [lastOps,replay,Instruction.put,Instruction.dest,Instruction.value,Finsupp.update_apply,c]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := done
  exact ⟨(Steps.block Controller.rootRead sa).seq (Steps.block Controller.rootSave sb),
    (fA.mono (by decide : Finset.Ico 149 159 ⊆ Finset.Ico 149 178)).trans (fB.mono (by decide)),
    (fB 149 (by decide)).trans z0,(fB 150 (by decide)).trans z1,(fB 151 (by decide)).trans bb,
    (fB 152 (by decide)).trans step,(fB 153 (by decide)).trans z2,(fB 154 (by decide)).trans vec,
    h1,(fB 158 (by decide)).trans kk,h2,h3,h4,h5,h6,h7,(fB 40 (by decide)).trans keep40⟩

theorem root_layout_path (x : Ctx) {m : Memory} (raw : PacketData x.w x.payload m) (measured : Measures x m) :
    let u := evalBlock Controller.rootSave (evalBlock Controller.rootRead m)
    Steps x.w Controller.rootLayout m u 19 ∧ SameOutside (Finset.Ico 149 178) m u ∧ RootRegs x u := by
  have pos : 0 < x.stride := by unfold Ctx.stride page pageFactor; positivity
  have high := x.child_room
  have bound : x.base+(x.k.val+1)*x.stride ≤ x.w.hi := by
    change x.slot (x.k.val+1) ≤ _
    rw [← x.child_ptr]; omega
  have kc : x.k.val+1 ≤ (x.k.val+1)*x.stride := Nat.le_mul_of_pos_right _ pos
  obtain ⟨steps,fr,z0,z1,b,pg,z2,n2,common,level,child,act,original,offset,depth,cursor,dim⟩ :=
    root_regs x.payload.length x.common.length x.a.n x.k.val x.stride (treeDepth x.a.n)
      x.original_length raw.base raw.brkReg raw.head raw.brk measured.dim measured.firstPageEnd measured.depth
      (x.level_word raw) (depth_in_window x) (by omega) bound pos
  refine ⟨steps,fr,⟨z0,z1,b,pg,z2,n2,common,level,?_,act,original,offset,depth,cursor,dim⟩⟩
  rw [x.child_ptr]
  exact child

end LinftySVP.Layered.Main.Impl.Build
