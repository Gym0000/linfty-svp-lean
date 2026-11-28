import LinftySVP.Layered.Impl.ReduceBasis.MVExactProviderJoinV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactPrefixStartV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactCommitRunV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open ArrayAudit (facts)
set_option maxHeartbeats 1500000

/-- Exact administrative allowance including the final empty-link test. -/
theorem flatten_allowance (xs : List Chunk) :
    21+(walkFee xs+(6+0))=30+61*xs.length+50*(chunkQueries xs).length := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    simp only [walkFee,chunkQueries,List.flatMap_cons,List.length_append,List.length_cons] at *
    unfold itemFee SlideCopy.stepFee at *
    omega

structure VisitLayout where
  cursor : ℕ
  descriptor : ℕ
  dataCursor : ℕ
  childCount : ℕ
  changed : ℕ
  chunks : List ClosedChunk

def firstVisit (fp d : ℕ) : VisitLayout := ⟨firstScratch fp d,0,0,0,0,[]⟩

def visitFields {m d} (B : Mat m d) (s : Run (Change d)) (p fp count j : ℕ) (l : VisitLayout) :=
  initialControls fp ++ [field fp 0 m,field fp 1 d,field fp 2 p,field fp 9 count,
    field fp 10 (fp+96),field fp 11 l.cursor,field fp 12 s.localOps,field fp 13 s.peak,
    field fp 14 l.descriptor,field fp 15 l.dataCursor,field fp 16 l.childCount,field fp 17 l.changed,
    field fp 40 0,field fp 41 1,field fp 55 (d-j),field fp 54 (min d count-j),reg 234 (min d count-j),
    field fp 56 (firstNode (ClosedChunk.order l.chunks)),field fp 57 (ClosedChunk.newest l.chunks),
    field fp 58 s.calls.length,field fp 72 3,field fp 74 5,SlideMemory.basis p B,SlideMemory.change (fp+96) s.out]

def VisitAt {m d} (B : Mat m d) (p fp count j : ℕ) (l : VisitLayout) (u : Memory) :=
  SlideMemory.Known (visitFields B (conditionPrefix B j) p fp count j l) u ∧ ClosedChunk.Stored 0 l.chunks u

private theorem visit_start {m d} (B : Mat m d) (p fp count : ℕ) {u} (h : SlideMemory.Known (loopEntry B p fp count) u) :
    VisitAt B p fp count 0 (firstVisit fp d) u := by
  refine ⟨?_,trivial⟩
  simpa only [visitFields,loopEntry,Condition.emptyPrefix B 0 (Or.inl rfl),LLL.calls_nil,List.length_nil,
    Nat.sub_zero,firstVisit,ClosedChunk.order,List.map_nil,List.reverse_nil,firstNode,ClosedChunk.newest] using h

private theorem visit_guard {m d} (B : Mat m d) (p fp count j : ℕ) (l : VisitLayout) {u} (h : VisitAt B p fp count j l u) :
    u 234=((min d count-j:ℕ):ℤ) :=
  (scalar_holds ..).mp (known_of_mem (x := reg 234 (min d count-j)) h.1 (by simp [visitFields]))

private theorem visit_reset {m d} (B : Mat m d) (p fp count j : ℕ) (l : VisitLayout)
    (hp : 257 < p) (hf : 257 < fp) (nodes : ∀ c∈l.chunks, 257 < c.node) {u} (h : VisitAt B p fp count j l u) :
    VisitAt B p fp count j l (u.update ctl 1) := by
  have fr : SameOutside {ctl} u (u.update ctl 1) := SameOutside.update_singleton u ctl 1
  refine ⟨transport (D := {ctl}) ?_ fr h.1,?_⟩
  · simp only [visitFields,initialControls,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals first
      | (apply (park_scalar ..).mpr; simp [show ctl=256 from rfl] <;> omega)
      | (apply park_plane; intro i lo hi; simp [show ctl=256 from rfl]; omega)
  · have resetHigh (cs : List ClosedChunk) (next : ℕ) (before : ClosedChunk.Stored next cs u)
        (ordered : ∀ c∈cs, 257 < c.node) : ClosedChunk.Stored next cs (u.update ctl 1) := by
      induction cs generalizing next with
      | nil => trivial
      | cons c cs ih =>
        have hi := ordered c (by simp)
        refine ⟨ih _ before.1 (fun x hx => ordered x (by simp [hx])),?_,?_⟩
        · apply transport (D := {ctl}) _ fr before.2.1
          simp only [Chunk.words,safe_cons,safe_nil,and_true]
          repeat' apply And.intro
          all_goals apply (park_scalar ..).mpr <;> simp [show ctl=256 from rfl] <;> omega
        · apply DurableDir.keep before.2.2
          intro i lo _; exact fr _ (by simp [show ctl=256 from rfl]; omega)
    apply resetHigh _ _ h.2
    exact nodes

structure VisitOK {m d} (B : Mat m d) (fp j : ℕ) (l : VisitLayout) : Prop where
  ordered : ClosedChunk.Ordered (firstScratch fp d) l.chunks
  frontier : ClosedChunk.frontier (firstScratch fp d) l.chunks ≤ l.cursor
  cursor : firstScratch fp d ≤ l.cursor
  history : chunkQueries (ClosedChunk.order l.chunks)=(conditionPrefix B j).calls

private theorem nodes_above {floor cs} (floorHigh : 257 < floor) (ok : ClosedChunk.Ordered floor cs) :
    ∀ c∈cs, 257 < c.node := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact floorHigh.trans_le ok.2.1
    · exact ih ok.1 _ tail

private theorem saturate_count {m d} (B : Mat m d) (count : ℕ) :
    conditionPrefix B (min d count)=conditionPrefix B count := by
  by_cases h : count ≤ d
  · rw [min_eq_right h]
  · rw [min_eq_left (by omega),prefix_saturated B count (by omega)]; rfl

private theorem fold_exit {m d} (B : Mat m d) (p fp count : ℕ) (l : VisitLayout) (hp : 257 < p)
    (endB : p+2*(m*d)=fp) (ok : VisitOK B fp (min d count) l) :
    let s := conditionPrefix B count
    let floor := firstScratch fp d
    let endPos := l.cursor+5*s.calls.length
    Fragment (code ConditionProgram.flatten) (flatWrites fp l.cursor endPos)
      (VisitAt B p fp count (min d count) l)
      (fun v => SlideMemory.Known (frontInputs B s fp p (fp+96) l.cursor endPos) v ∧
        DurableDir (fp+96) endPos l.cursor s.calls v) := by
  intro s floor endPos
  have flo : fp+96 ≤ floor := by dsimp [floor,firstScratch]; omega
  have cur := ok.cursor
  have flat := uniformPaid (flatten_uniform fp floor l.cursor (ClosedChunk.order l.chunks) (by omega) flo cur
    (ClosedChunk.rooms ok.ordered ok.frontier))
  rw [(ok.history.trans (congrArg Run.calls (saturate_count B count)))] at flat
  have entry (u : Memory) (h : VisitAt B p fp count (min d count) l u) :
      SlideMemory.Known (flatInputs fp (firstNode (ClosedChunk.order l.chunks)) l.cursor) u ∧
      Chain floor l.cursor (ClosedChunk.order l.chunks) u := by
    refine ⟨?_,ClosedChunk.as_chain ok.ordered h.2 ok.frontier⟩
    apply known_of_subset _ h.1
    intro x hit
    simp [flatInputs] at hit
    rcases hit with rfl|rfl|rfl|rfl <;> simp [visitFields,initialControls]
  apply SlideCount.retain (flat.weaken entry (fun _ h => h)) (fun _ => id)
  intro u v h fr out
  have first := h.1
  rw [saturate_count B count] at first
  let src := visitFields B s p fp count (min d count) l
  have ent : Journal.At (.entry src) u := fun _ h => known_of_mem first h
  refine ⟨?_,fun m agree => out.2 m (fun i li hi => agree i (flo.trans li) hi)⟩
  apply Journal.read (Journal.record ent fr out.1)
  simp only [src,visitFields,initialControls,frontInputs,publishFields,List.cons_append,List.nil_append]
  slide_read_sources
  all_goals first
    | (apply (park_scalar ..).mpr; simp [flatWrites,flatOpenWrites,walkWrites,itemHeadWrites,
        SlideCount.scratch,SlideCopy.ctr,Port.reg,show ctl=256 from rfl] <;> omega)
    | (apply park_plane; intro i lo hi; simp [flatWrites,flatOpenWrites,walkWrites,itemHeadWrites,
        SlideCount.scratch,SlideCopy.ctr,Port.reg,show ctl=256 from rfl]; dsimp only [firstScratch] at cur; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
