import LinftySVP.Layered.Impl.Leaf.LoopState
import LinftySVP.Layered.Impl.Leaf.Descriptor

/-! Compute the actual append slot and park the six-word physical descriptor
consumed by leafLimit and leafNext. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Stage

open Algorithm Structured Model Kit Workspace LoopState

private def addresses : Ops :=
  [.const 192 0,.add 7 207 192,.add 10 208 192,.add 126 180 192,.add 128 179 192,
    .mul 127 9 128,.add 127 209 127]
def addressWrites : Finset ℕ := {192,7,10,126,128,127}
def code : Text := .seq (block addresses) Descriptor.code
def cost := 23

variable {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}

def descriptor (x : View a w d c) (left len : ℕ) :=
  Descriptor.words x.child.ptr left len x.geom.proposal (x.dest len) (2*a.n)

structure Ready (x : View a w d c) (left : ℕ) (xs : List (Vec a.n)) (m : Memory) : Prop where
  live : Live x left xs m
  child : m 7 = x.child.ptr
  cap : m 10 = Lcap a.n
  saved : Copy.Stored m x.spill (descriptor x left xs.length)

private theorem place {w : Window} {m : Memory} {child cap src base stride left len : ℕ}
    (r207 : m 207 = child) (r208 : m 208 = cap) (r180 : m 180 = src)
    (r179 : m 179 = stride) (r209 : m 209 = base) (r4 : m 4 = left) (r9 : m 9 = len)
    (room : ctl < w.hi)
    (C : child ≤ w.hi) (K : cap ≤ w.hi) (S : src ≤ w.hi) (B : base ≤ w.hi)
    (N : stride ≤ w.hi) (L : len ≤ w.hi) (M : len*stride ≤ w.hi) :
    let u := evalBlock addresses m
    Steps w (block addresses) m u 7 ∧ SameOutside addressWrites m u ∧
      Descriptor.Arguments u child left len src (base+len*stride) stride ∧ u 10 = cap := by
  let ops : List Merge.Words.Instruction :=
    [.lit 192 0,.add 7 207 192 child 0,.add 10 208 192 cap 0,.add 126 180 192 src 0,
      .add 128 179 192 stride 0,.mul 127 9 128 len stride,.add 127 209 127 base (len*stride)]
  have h : Merge.Words.valid w addressWrites ops m := by
    simp [ops,Merge.Words.valid,Merge.Words.Instruction.legal,Merge.Words.Instruction.put,
      Merge.Words.Instruction.dest,Merge.Words.Instruction.value,Finsupp.update_apply,addressWrites,
      r207,r208,r180,r179,r209,r9,C,K,S,B,N,L,M]
  obtain ⟨safe,touch,eq⟩ := Merge.Words.trace room h
  change safeBlock w addresses m at safe
  change writesIn addressWrites addresses m at touch
  change evalBlock addresses m = _ at eq
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_⟩
  rw [eq]
  constructor
  · constructor <;> simp [ops,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
      Merge.Words.Instruction.value,Finsupp.update_apply,r4,r9]
  · simp [ops,Merge.Words.replay,Merge.Words.Instruction.put,Merge.Words.Instruction.dest,
      Merge.Words.Instruction.value,Finsupp.update_apply]

private theorem address_path (x : View a w d c) {left : ℕ} {xs : List (Vec a.n)} {m : Memory}
    (live : Live x left xs m) :
    let u := evalBlock addresses m
    Steps w (block addresses) m u 7 ∧ SameOutside addressWrites m u ∧
      Descriptor.Arguments u x.child.ptr left xs.length x.geom.proposal (x.dest xs.length) (2*a.n) ∧
      u 10 = Lcap a.n := by
  have endChild := x.child_room
  have pr := x.proposal_room
  have room : ctl < w.hi := by change 256 < _; have := w.above; have := live.ready.packet.room; omega
  have t : x.retained+(2*a.n)*xs.length+1 ≤ x.child.ptr := x.list_room live.cap
  have pad := packet_capacity a.n a.S
  have e : Lcap a.n ≤ (4*a.n+16)*Lcap a.n := Nat.le_mul_of_pos_left _ (by omega)
  have pg := x.spill_room
  have stride : 2*a.n ≤ w.hi := by have := x.geom.coeffEnd; omega
  have len : xs.length ≤ w.hi := live.cap.trans (by omega)
  have mul : xs.length*(2*a.n) ≤ w.hi := by rw [Nat.mul_comm xs.length]; omega
  have eq : x.retained+xs.length*(2*a.n) = x.dest xs.length := by
    unfold View.dest; rw [Nat.mul_comm xs.length]
  have h := live.ready
  have ran := place h.child h.cap h.geometry.proposal h.geometry.stride h.retained
    live.counter live.count room (by omega) (by omega) (by omega) (by omega) stride len mul
  rwa [eq] at ran

theorem path (x : View a w d c) {left : ℕ} {xs : List (Vec a.n)} {m : Memory}
    (input : Live x left xs m) (leftFit : left ≤ Lcap a.n) :
    ∃ u, Steps w code m u cost ∧ SameOutside (footprint w) m u ∧ Ready x left xs u ∧
      u 3 = m 3 ∧ u 5 = m 5 ∧
      ∀ i, x.spill+6 ≤ i → u i = m i := by
  have lo := w.above
  have s := x.spill_room
  have p := x.proposal_room
  have p_def := x.proposal_def
  have ctop := x.child_room
  have croom := x.list_room input.cap
  have cl := x.retained_low
  have spLo : 257 < x.spill := by unfold View.spill; omega
  have ds : x.retained ≤ x.dest xs.length := by unfold View.dest; omega
  have top := packet_capacity a.n a.S
  have cap : Lcap a.n ≤ w.hi := by
    have h := Nat.le_mul_of_pos_left (Lcap a.n) (show 0 < 4*a.n+16 by omega)
    omega
  have addr := address_path x input
  obtain ⟨run,af,args,put⟩ := addr
  let v := evalBlock addresses m
  have live := LoopState.keep_regs input af (by decide) (by decide)
  have s0 : Descriptor.spillBase w x.req.payload.length = x.spill := rfl
  have w0 : ∀ z ∈ descriptor x left xs.length, bits z ≤ (w.env 0).width := by
    intro z hz
    simp only [descriptor,Descriptor.words,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    · exact address_word (by omega)
    · exact address_word (leftFit.trans cap)
    · exact address_word (input.cap.trans cap)
    · exact address_word (by omega)
    · exact address_word (addr := x.dest xs.length) (by omega)
    · exact address_word (by have := x.geom.coeffEnd; omega)
  have fits : x.spill+6 ≤ w.hi := by unfold packetPadding at top; omega
  obtain ⟨u,save,frame,data⟩ := Descriptor.path live.ready.packet.base live.ready.packet.head args
    (s0.symm ▸ fits) w0
  rw [s0] at frame data
  have high (i : ℕ) (hi : x.spill+6 ≤ i) : u i = m i := by
    have owned : 257 < x.spill := by unfold View.spill; omega
    exact (frame i (by simp [Descriptor.writes,Finset.mem_Ico]; omega)).trans
      (af i (by simp [addressWrites]; omega))
  have regs : ∀ i ∈ liveRegs, u i = v i := by
    intro i hi
    have bank := Finset.mem_range.mp ((by decide : liveRegs ⊆ Finset.range 258) hi)
    apply frame
    intro he
    simp only [Descriptor.writes,Finset.mem_union] at he
    rcases he with e|e
    · exact Finset.disjoint_left.mp (by decide) hi e
    · have below := (Finset.mem_Ico.mp e).1; unfold View.spill at below; omega
  have dataKeep : ∀ i ∈ keptCells x xs.length, u i = v i := by
    intro i hi
    have a := x.geom.inverseEnd
    have b := x.geom.proposalEnd
    have low := x.geom.basisLow
    have endB := x.geom.basisEnd
    have endC := x.geom.centerEnd
    simp [keptCells,packetCells,inverseCells,VectorScan.cells,Finset.mem_Ico] at hi
    apply frame
    intro h
    change i ∈ ({130,131} : Finset ℕ) ∪ Finset.Ico x.spill (x.spill+6) at h
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at h
    unfold View.dest at hi
    omega
  have geom := live.ready.geometry
  have register (i : ℕ) (hi : i ∈ GeometryLayout.paramsCells) := regs i (Finset.mem_union_right _ hi)
  have after := LoopState.keep live (fun i hi => regs i (Finset.mem_union_left _ hi)) dataKeep
    ⟨(register 27 (by decide)).trans geom.dim,(register 178 (by decide)).trans geom.two,
      (register 179 (by decide)).trans geom.stride,(register 180 (by decide)).trans geom.proposal,
      (register 181 (by decide)).trans geom.coeff,(register 182 (by decide)).trans geom.inverse,
      (register 183 (by decide)).trans geom.basis,(register 184 (by decide)).trans geom.center⟩
  have s₁ : w.ptr ≤ x.spill := by unfold View.spill; omega
  have f₁ : addressWrites ⊆ Finset.range 258 := by decide
  have before := (af.mono (f₁.trans Finset.subset_union_left)).trans (frame.mono (Descriptor.owned s₁ fits))
  have low (i : ℕ) (hi : i ≤ 10) : u i = v i :=
    frame i (by simp [Descriptor.writes,Finset.mem_Ico,show ¬x.spill ≤ i by omega]; omega)
  exact ⟨u,run.seq save,before,⟨after,(low 7 (by decide)).trans args.child,(low 10 (by decide)).trans put,data⟩,
    (low 3 (by decide)).trans (af 3 (by decide)),(low 5 (by decide)).trans (af 5 (by decide)),high⟩

end LinftySVP.Layered.Main.Impl.Leaf.Stage
