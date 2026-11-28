import LinftySVP.Layered.Impl.Build.RootAddresses

/-! Exact writes and preserved reads of the initialization preceding the first activation. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit
open Merge.Words
open private Controller.rootRead Controller.rootSave from LinftySVP.Layered.Impl.Build.NodeEntry

structure RootReady (x : Ctx) (m : Memory) : Prop where
  base : m 0 = x.w.ptr
  brkReg : m 1 = 257
  top : m 2 = x.w.hi
  header : m x.w.ptr = x.payload.length
  payload : Stored m (x.w.ptr+1) x.payload
  directory : Stored m x.base [(x.base : ℤ),x.stride,x.child.ptr,x.common.length,treeDepth x.a.n,x.a.n]
  link : m (x.child.ptr-1) = x.w.ptr
  zero : m 149 = 0
  one : m 150 = 1
  basePtr : m 151 = x.base
  width : m 154 = (2*x.a.n : ℕ)
  len : m 156 = x.common.length
  level : m 158 = x.k.val
  active : m 164 = x.base
  prefixPtr : m 171 = (x.w.ptr+1 : ℕ)
  offsetPtr : m 172 = (x.w.ptr+x.common.length+2 : ℕ)

def frontWrites (base cp : ℕ) :=
  Finset.Ico 3 257 ∪ Finset.Ico base (base+6) ∪ {cp-1}

private theorem link_path {w : Window} {m : Memory} (c : ℕ) (child : m 159 = c)
    (one : m 150 = 1) (base : m 0 = w.ptr) (low : w.ptr < c) (room : c ≤ w.hi) :
    let ops : Ops := [.sub 173 159 150,.store 173 0]
    Steps w (block ops) m (evalBlock ops m) 2 ∧ SameOutside ({173,c-1} : Finset ℕ) m (evalBlock ops m) ∧
      evalBlock ops m (c-1) = w.ptr := by
  have above := w.above
  let tr : List Instruction := [.sub 173 159 150 c 1,.store 173 0 (c-1) w.ptr]
  have valid : Merge.Words.valid w {173,c-1} tr m := by
    simp (disch := omega) [tr,Merge.Words.valid,Instruction.legal,Instruction.put,Instruction.dest,Instruction.value,
      Finsupp.update_apply,base,one,child] <;> omega
  obtain ⟨safe,fr,ev⟩ := Merge.Words.trace (by change 256 < _; omega) valid
  change evalBlock [.sub 173 159 150,.store 173 0] m = _ at ev
  exact ⟨Steps.block _ safe,evalBlock_frame fr,by rw [ev]; simp [tr,replay,Instruction.put,Instruction.dest,
    Instruction.value,Finsupp.update_apply]⟩

private theorem raw_preserved {x : Ctx} {m u : Memory} (h : PacketData x.w x.payload m)
    (eqn : SameOutside (Finset.Ico 3 257) m u) : PacketData x.w x.payload u := by
  have hi := x.w.above
  exact ⟨(eqn 0 (by decide)).trans h.base,(eqn 1 (by decide)).trans h.brkReg,(eqn 2 (by decide)).trans h.top,
    (eqn 257 (by decide)).trans h.brk,h.room,(eqn _ (by simp; omega)).trans h.head,
    fun i hh => (eqn _ (by simp; omega)).trans (h.word i hh)⟩

theorem front_path (x : Ctx) {m : Memory} (raw : PacketData x.w x.payload m) :
    ∃ z k, Steps x.w Controller.startFront m z k ∧ k ≤ 7*treeDepth x.a.n+34*x.a.S+5*x.a.n+151 ∧
      SameOutside (frontWrites x.base x.child.ptr) m z ∧ RootReady x z := by
  obtain ⟨u,k,measure,km,fm,sizes⟩ := measures_path x raw
  obtain ⟨lay,fl,rs⟩ := root_layout_path x (raw_preserved raw fm) sizes
  let v := evalBlock Controller.rootSave (evalBlock Controller.rootRead u)
  change RootRegs x v at rs
  have pre : SameOutside (Finset.Ico 3 257) m v :=
    fm.trans (fl.mono (by decide : Finset.Ico 149 178 ⊆ Finset.Ico 3 257))
  have packet := raw_preserved raw pre
  have above := x.w.above
  have between := x.scalar_room (i := 0) (Nat.zero_le _)
  rw [x.slot_zero] at between
  have hi := x.child_room
  have dep := depth_in_window x
  have dim := x.original_length
  have length : x.w.ptr+x.payload.length+1 = x.base := rfl
  let vals : List (Moves.Reg × ℕ) := [(151,x.base),(152,x.stride),(159,x.child.ptr),
    (156,x.common.length),(177,treeDepth x.a.n),(40,x.a.n)]
  have inputs (reg) (hr : reg ∈ vals) : reg.1.val ≠ 170 ∧ v reg.1.val = reg.2 ∧ reg.2 ≤ x.w.hi := by
    simp only [vals,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨by dsimp only; decide,?_,?_⟩
    all_goals first | exact rs.base | exact rs.stride | exact rs.child | exact rs.prefixLength |
      exact rs.depth | exact rs.dim | dsimp only; omega
  obtain ⟨s,stores,fs,table,atEnd⟩ := Moves.store_path (w := x.w) vals x.base v rs.cursor rs.one
    (by omega) (by change x.base+6 ≤ _; omega) inputs
  have lowerReg (i : ℕ) (bound : i < 257) (ne : i ≠ 170) : s i = v i :=
    fs i (by simp [Moves.storeWrites,Finset.mem_Ico]; omega)
  obtain ⟨last,fe,link⟩ := link_path x.child.ptr ((lowerReg 159 (by decide) (by decide)).trans rs.child)
    ((lowerReg 150 (by decide) (by decide)).trans rs.one) ((lowerReg 0 (by decide) (by decide)).trans packet.base)
    (by omega) (by omega)
  let z := evalBlock [.sub 173 159 150,.store 173 0] s
  have reg (i : ℕ) (bound : i < 170 ∨ i = 171 ∨ i = 172) : z i = v i :=
    (fe i (by simp; omega)).trans (lowerReg i (by omega) (by omega))
  have all : SameOutside (frontWrites x.base x.child.ptr) m z :=
    (pre.mono (by intro i h; exact Finset.mem_union_left _ (Finset.mem_union_left _ h))).trans
      ((fs.mono (by intro i h; simp [Moves.storeWrites,frontWrites,vals,Finset.mem_Ico] at h ⊢; omega)).trans
      (fe.mono (by intro i h; simp [frontWrites,Finset.mem_Ico] at h ⊢; omega)))
  have before (i : ℕ) (lo : x.w.ptr ≤ i) (hi : i < x.base) : z i = m i :=
    all i (by simp [frontWrites,Finset.mem_Ico]; omega)
  refine ⟨z,_,measure.seq (lay.seq (stores.seq last)),by change k+(19+(2*6+2)) ≤ _; omega,all,
    ⟨(reg 0 (by decide)).trans packet.base,(reg 1 (by decide)).trans packet.brkReg,
    (reg 2 (by decide)).trans packet.top,(before _ le_rfl x.base_low).trans raw.head,?_,?_,link,
    (reg 149 (by decide)).trans rs.zero,(reg 150 (by decide)).trans rs.one,(reg 151 (by decide)).trans rs.base,
    (reg 154 (by decide)).trans rs.vec,(reg 156 (by decide)).trans rs.prefixLength,(reg 158 (by decide)).trans rs.level,
    (reg 164 (by decide)).trans rs.active,(reg 171 (by decide)).trans rs.original,(reg 172 (by decide)).trans rs.offset⟩⟩
  · intro i hit; exact (before _ (by omega) (by omega)).trans (raw.word i hit)
  · change Stored z x.base (vals.map (fun t => (t.2 : ℤ)))
    exact table.keep (fun i lo hi => fe i (by simp; change i < x.base+6 at hi; omega))

end LinftySVP.Layered.Main.Impl.Build
