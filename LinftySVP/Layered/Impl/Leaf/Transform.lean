import LinftySVP.Layered.Impl.Leaf.Selection
import LinftySVP.Layered.Impl.Leaf.Rank

/-! The proposal executes the rank draw, the exact geometry on a successful
rank, and the retention draw on the half-open cube. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Transform

open Algorithm Structured Model Kit Workspace LoopState Pilot ReduceBasis
open scoped Classical
open private SamplerCache.loadMoves SamplerCache.width from LinftySVP.Layered.Impl.Leaf.SamplerCache

def branch : Text := .ifPos 5 (.seq ProposalGeometry.code Selection.code) .skip
def code : Text := .seq SamplerCache.load (.seq Rank.code branch)

def geometricCost (a : Input) :=
  ProposalGeometry.cost a.n (Budgets.B a) (Budgets.invBits a) (Budgets.projBits a)

def branchCost {a : Input} (d : GridData a.n) := 1+geometricCost a+Selection.bound a.S d
def bound {a : Input} (d : GridData a.n) :=
  10+((16+CoordinateDraw.ops (proposalModulus d) (attempts a.n a.S)+5)+branchCost d)

def law {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n) : Answer ℕ → PMF (Answer (Option (Vec n)))
  | .error e => PMF.pure (.error e)
  | .ok k => Selection.law S d (Leaf.point d c k)

theorem law_eq {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n) :
    (uniform (proposalModulus d) (attempts n S)).value.bind (law S d c) = (decision S d c).value := by
  rw [decision,andThen,Comp.value_bind]
  congr 1
  funext a
  cases a with
  | error e => exact (Comp.value_pure _).symm
  | ok k =>
    rw [Comp.value_pay]
    by_cases h : Leaf.point d c k ∈ cube (Leaf.radius d)
    · rw [ite_eq_left h,law,Selection.law,ite_eq_left h,andThen,Comp.value_bind]
      apply bind_congr_support
      intro u _
      cases u <;> simp [Selection.choose,Except.map,costed_value]
    · rw [ite_eq_right h,law,Selection.law,ite_eq_right h,Comp.value_pure]

theorem geometry_owned {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}
    (x : View a w d c) : ProposalGeometry.writes x.geom ⊆ footprint w := by
  have bp : w.ptr ≤ x.geom.proposal := by rw [x.proposal_def]; unfold View.spill; omega
  have bc : w.ptr ≤ x.geom.coeff := by rw [x.coeff_def]; unfold View.spill; omega
  have reg (r : ℕ) (hi : r < 258) : r ∈ footprint w := Finset.mem_union_left _ (Finset.mem_range.mpr hi)
  intro r hr
  simp only [ProposalGeometry.writes,VectorScan.writes,Finset.mem_union] at hr
  rcases hr with ((s|s)|(s|s))|(s|s)
  · exact reg r (VectorScan.scratch_bank s)
  · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨bp.trans (Finset.mem_Ico.mp s).1,
      (Finset.mem_Ico.mp s).2.trans_le (GeometryLayout.words_bounds (x := x.geom)).2.2.2.2.2.1⟩)
  · exact reg r (VectorScan.scratch_bank s)
  · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨bc.trans (Finset.mem_Ico.mp s).1,
      (Finset.mem_Ico.mp s).2.trans_le x.geom.coeffEnd⟩)
  · exact reg r (Finset.mem_range.mp ((by decide : ProposalGeometry.checkWrites ⊆ Finset.range 258) s))
  · exact reg r (Finset.mem_range.mp ((by decide : Cube.writes ⊆ Finset.range 258) s))

variable {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}

def post (x : View a w d c) (left : ℕ) (xs : List (Vec a.n)) (m u : Memory) : Prop :=
  Live x left xs u ∧ SameOutside (footprint w) m u ∧
    Selection.result x.geom.proposal (Selection.decode (n := a.n) x.geom.proposal u) u ∧
    (∀ z, Selection.decode (n := a.n) x.geom.proposal u = .ok (some z) →
      ∀ word ∈ wordsV z, bits word ≤ (w.env 0).width)

private theorem success_path (x : View a w d c) {r : Reduction} {left rank : ℕ} {xs : List (Vec a.n)} {m : Memory}
    (entry : Live x left xs m) (wide : SamplerCache.Widths a d) (rd : m 45 = rank)
    (status : m 5 = 1) (geom : Displacement.Values d m)
    (node : NodeAt r a d 0 c) (words : x.req.widthOK) (small : rank < proposalModulus d) :
    ∃ u k, Steps w ProposalGeometry.code m u k ∧ k ≤ geometricCost a ∧
      Live x left xs u ∧ SameOutside (footprint w) m u ∧
      Copy.Stored u x.geom.proposal (wordsV (Leaf.point d c rank)) ∧
      (u 3 = 1 ↔ Leaf.point d c rank ∈ cube (Leaf.radius d)) ∧ (u 3 = 0 ∨ u 3 = 1) ∧ u 5 = 1 ∧
      (∀ word ∈ wordsV (Leaf.point d c rank), bits word ≤ (w.env 0).width) := by
  let b := Budgets.geometry x.fits.2 words ((cast_bits_le small.le).trans wide.modulus) wide.radix wide.half wide.radius
  obtain ⟨offsets,basis⟩ := LoopState.source entry.ready.packet
  obtain ⟨u,k,run,kb,frame,data,inside,on,wb,params⟩ := ProposalGeometry.path
    entry.ready.geometry geom rd offsets basis entry.ready.inverse b
  have pl : ¬x.geom.proposal ≤ 5 := by rw [x.proposal_def]; unfold View.spill; omega
  have cl : ¬x.geom.coeff ≤ 5 := by rw [x.coeff_def]; unfold View.spill; omega
  have keep : 5 ∉ ProposalGeometry.writes x.geom := by
    simp [ProposalGeometry.writes,VectorScan.writes,VectorScan.scratch,VectorScan.cells,
      ProposalGeometry.checkWrites,Cube.writes,Geometry.faceWrites,Finset.mem_Ico,show ctl = 256 from rfl,pl,cl]
  refine ⟨u,k,run,kb,LoopState.after_geometry entry frame params,frame.mono (geometry_owned x),
    data,inside,on,(frame 5 keep).trans status,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ : ∃ i : Fin a.n, z ∈ wordsQ (Leaf.point d c rank i) := by
    simpa [wordsV,List.mem_flatten,List.mem_ofFn] using hz
  have h : Rows.projectedBits a.n b.forwardBits ≤ (w.env 0).width := by
    unfold Rows.projectedBits
    have := b.forwardFit
    omega
  simp only [wordsQ,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl
  · exact (wb i).num.trans h
  · exact (wb i).den.trans h

private def chosen (x : View a w d c) {r : Reduction} {left : ℕ} {xs : List (Vec a.n)} {m : Memory}
    (entry : Live x left xs m) (wide : SamplerCache.Widths a d)
    (node : NodeAt r a d 0 c) (words : x.req.widthOK) (geom : Displacement.Values d m)
    (ok : (∃ k < proposalModulus d, Rank.decode m = .ok k) ∨ Rank.decode m = .error .random)
    (signal : Rank.result (Rank.decode m) m) :
    Prime.Execution w branch m (branchCost d) (law a.S d c (Rank.decode m))
      (Selection.decode (n := a.n) x.geom.proposal) (post x left xs m) := by
  have room : ctl < w.hi := by change 256 < _; have := entry.ready.packet.room; have := w.above; omega
  by_cases h : ∃ k < proposalModulus d, Rank.decode m = .ok k
  · let k := h.choose
    have rank : Rank.decode m = .ok k := h.choose_spec.2
    have sig : m 5 = 1 ∧ m 45 = k := (rank ▸ signal).2
    let path := success_path x entry wide sig.2 sig.1 geom node words h.choose_spec.1
    let u := path.choose
    let j := path.choose_spec.choose
    have run := path.choose_spec.choose_spec
    let coin := Selection.execute x run.2.2.1 wide (proposal_count node).1 (Leaf.point d c k)
      run.2.2.2.2.1 run.2.2.2.2.2.1 run.2.2.2.2.2.2.1 run.2.2.2.2.2.2.2.1
    let combined := Prime.Execution.before run.1 coin
    have bitsOne : bits (1:ℤ) ≤ (w.env 0).width := address_word (addr := 1) (by change 256 < w.hi at room; omega)
    have yes : 0 < m 5 := by rw [sig.1]; decide
    have all := Prime.Execution.ifTrue (r := 5) yes room (sig.1 ▸ bitsOne) combined .skip
    rw [rank,law]
    let lift := all.weaken (J := branchCost d) (by unfold branchCost; have := run.2.1; omega)
      (fun _ h => h)
    refine ⟨lift.exec,lift.bounded,?_,lift.distribution,lift.time,lift.prefix⟩
    intro st hs z hz
    have ret := lift.after st hs z hz
    refine ⟨ret.1,run.2.2.2.1.trans ret.2.1,ret.2.2,?_⟩
    intro y eq
    have hit : Except.ok (some y) ∈ (Selection.law a.S d (Leaf.point d c k)).support := by
      rw [← lift.distribution st hs]
      exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,eq⟩
    have same := Selection.kept hit
    rw [same]
    exact run.2.2.2.2.2.2.2.2
  · have rank := ok.resolve_left h
    have sig : m 3 = 0 ∧ m 5 = -3 := by rw [rank] at signal; exact signal
    let u := m.update ctl 1
    have off : ¬0 < m 5 := by rw [sig.2]; decide
    have bw : bits (-3 : ℤ) ≤ (w.env 0).width := address_word (addr := 3) (by change 256 < w.hi at room; omega)
    have step : Steps w branch m u 3 := Steps.ifFalse (r := 5) off room (sig.2 ▸ bw) (Steps.skip w m)
    have bf : SameOutside ({ctl} : Finset ℕ) m u := (SameOutside.refl _ _).update (by simp) 1
    have done : Selection.result x.geom.proposal (.error .random : Answer (Option (Vec a.n))) u :=
      ⟨rfl,(bf 3 (by decide)).trans sig.1,(bf 5 (by decide)).trans sig.2⟩
    have read := Selection.read_result done
    rw [rank,law]
    exact (Prime.Execution.deterministic step _ (post x left xs m)
      ⟨LoopState.keep_regs entry bf (by decide) (by decide),
        bf.mono ((by decide : ({ctl} : Finset ℕ) ⊆ Finset.range 258).trans Finset.subset_union_left),
        by change Selection.result _ (Selection.decode (n := a.n) _ u) u; rw [read]; exact done,fun y he => by rw [read] at he; cases he⟩ _ read).weaken (by unfold branchCost Selection.bound; omega) (fun _ h => h)

def execute (x : View a w d c) {r : Reduction} {left : ℕ} {xs : List (Vec a.n)} {m : Memory}
    (entry : Live x left xs m) (wide : SamplerCache.Widths a d)
    (node : NodeAt r a d 0 c) (words : x.req.widthOK) :
    Prime.Execution w code m (bound d) (decision a.S d c).value
      (Selection.decode (n := a.n) x.geom.proposal) (post x left xs m) := by
  have room : ctl < w.hi := by change 256 < _; have := entry.ready.packet.room; have := w.above; omega
  let load := SamplerCache.load_path entry.ready.cache wide room x.fits.2
  let v := load.choose
  have out := load.choose_spec
  let K := 16+CoordinateDraw.ops (proposalModulus d) (attempts a.n a.S)+5
  let μ := (uniform (proposalModulus d) (attempts a.n a.S)).value
  have pos := proposalModulus_positive node
  have wf := SamplerCache.draw_width pos x.fits.2 (wide.modulus.trans (by omega : Budgets.B a ≤ _))
  have width : bits (proposalModulus d : ℤ) ≤ (w.env 0).width := wide.modulus.trans (by have := SamplerCache.width x.fits.2; omega)
  let draw := Rank.execution pos w v out.2.2.1 (by change 256 < w.hi at room; omega) width wf
  let postRank (u : Memory) := SameOutside Rank.writes v u ∧ Rank.result (Rank.decode u) u ∧ Rank.decode u ∈ μ.support
  let picked : Prime.Execution w Rank.code v K μ Rank.decode postRank :=
    { draw with after := fun st he z hz => ⟨(draw.after st he z hz).1,(draw.after st he z hz).2,by
        change Rank.decode z.2.mem ∈ (uniform (proposalModulus d) (attempts a.n a.S)).value.support
        rw [← draw.distribution st he]
        exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩⟩ }
  let next (u : Memory) (hu : postRank u) :
      Prime.Execution w branch u (branchCost d) (law a.S d c (Rank.decode u)) (Selection.decode (n := a.n) x.geom.proposal)
        (post x left xs m) := by
    have keep := out.2.1.union_trans hu.1
    have safe : SamplerCache.loadWrites ∪ Rank.writes ⊆ Finset.range 258 := by decide
    have bank : Disjoint liveRegs (SamplerCache.loadWrites ∪ Rank.writes) := by decide
    have here := LoopState.keep_regs entry keep bank safe
    let run := chosen x here wide node words (out.2.2.2.keep hu.1 (by decide))
      (SamplerCache.uniform_support hu.2.2) hu.2.1
    exact run.weaken le_rfl (fun _ hf =>
      ⟨hf.1,(keep.mono (safe.trans Finset.subset_union_left)).trans hf.2.1,hf.2.2⟩)
  let both := Prime.Execution.before out.1 (picked.seq (g := law a.S d c) next)
  rw [← law_eq a.S d c]
  exact both

end LinftySVP.Layered.Main.Impl.Leaf.Transform
