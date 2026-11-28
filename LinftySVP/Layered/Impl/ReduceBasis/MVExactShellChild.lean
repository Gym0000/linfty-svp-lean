import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitOpenV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitDispatchV6

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open private field_to_heap_in write_park_in from LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitCommitV6

local macro "header_step" w:ident fp:ident c:ident dest:num src:num value:term : tactic => `(tactic|
  (apply Top.advanceP (field_to_heap_in $w $fp $c $dest $src $value (by omega) (by omega) (by omega) (by omega)
    (by first | assumption | omega | (simp only [SlidePort.scratchBase,SlidePort.dataBase,SlidePort.descBase,SlidePort.outputBase,
      SlidePort.coeffBase,SlidePort.changeBase,SlidePort.basisBase,SlideCalls.frameWords] <;> omega)))
   · unfold childHeaderNeeds childLayoutFields; glue_read_fields
   · intro i h; simp [childHeaderWrites] at *; omega))

private theorem fieldsIn {m d} (w : Window) (D : Mat m d) (fp c : ℕ) (hf : 257<fp) (above : fp+96≤c)
    (mh : m<w.hi) (dh : d<w.hi) (top : SlidePort.scratchBase c (Mapped.shortArgs D) .shortVia < w.hi) :
    Top.PRule w (code (seqs childFieldParts)) (childHeaderWrites c) (childHeaderNeeds D fp c)
      (childArgumentFields D c) 90 := by
  have halfR : half d≤d := by unfold half; omega
  have ready := top
  dsimp only [SlidePort.scratchBase,SlidePort.dataBase,SlidePort.descBase,SlidePort.outputBase,
    SlidePort.coeffBase,SlidePort.changeBase,SlidePort.basisBase,SlideCalls.frameWords] at ready
  change Top.PRule w (seqs (childFieldParts.map code)) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 6+(6+(6+(6+(6+(6+(6+(6+(6+(6+(6+(6+(6+(6+(6+(0)))))))))))))))) ?_ (by decide)
  header_step w fp c 0 0 m
  header_step w fp c 1 55 d
  header_step w fp c 2 61 (SlidePort.basisBase c)
  header_step w fp c 3 62 (SlidePort.changeBase c m d)
  header_step w fp c 4 63 (SlidePort.coeffBase c m d)
  header_step w fp c 5 5 (half d)
  header_step w fp c 6 40 0
  header_step w fp c 7 40 0
  header_step w fp c 8 40 0
  header_step w fp c 9 40 0
  header_step w fp c 10 64 (SlidePort.outputBase c m d)
  header_step w fp c 11 67 (SlidePort.scratchBase c (Mapped.shortArgs D) .shortVia)
  header_step w fp c 14 65 (SlidePort.descBase c m d)
  header_step w fp c 15 66 (SlidePort.dataBase c (Mapped.shortArgs D) .shortVia)
  header_step w fp c 16 40 0
  exact Top.finishP (by unfold childArgumentFields; glue_read_fields)

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· glue_read_fields); (· intro i h; simp [parkWrites] at *; omega)))
private theorem parkIn (w : Window) (fp cur : ℕ) (hf : 257<fp) (fresh : fp+96≤cur) (room : cur+7<w.hi) :
    Top.PRule w (code ConditionProgram.park) (parkWrites cur)
      ([reg 14 fp,field fp 11 cur]++savedRegisters (visitSaved fp)) (savedWords cur (visitSaved fp)) 24 := by
  change Top.PRule w (seqs [readParent 11 151,writePark 0 14,writePark 1 15,writePark 2 16,
    writePark 3 17,writePark 4 18,writePark 5 19,writePark 6 24]) _
    [reg 14 fp,field fp 11 cur,reg 14 fp,reg 15 0,reg 16 0,reg 17 0,reg 18 0,reg 19 0,reg 24 0]
    [field cur 0 fp,field cur 1 0,field cur 2 0,field cur 3 0,field cur 4 0,field cur 5 0,field cur 6 0] _
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+(3+(3+(3+(3+(3+0)))))))) ?_ (by decide)
  adv (read_parent_in w fp 11 cur 151 hf (by omega) (Top.bitsBelow (by omega)))
  adv (write_park_in w cur 0 fp 14 (by decide) (by omega) (by omega) (by omega))
  adv (write_park_in w cur 1 0 15 (by decide) (by omega) (by omega) (by omega))
  adv (write_park_in w cur 2 0 16 (by decide) (by omega) (by omega) (by omega))
  adv (write_park_in w cur 3 0 17 (by decide) (by omega) (by omega) (by omega))
  adv (write_park_in w cur 4 0 18 (by decide) (by omega) (by omega) (by omega))
  adv (write_park_in w cur 5 0 19 (by decide) (by omega) (by omega) (by omega))
  adv (write_park_in w cur 6 0 24 (by decide) (by omega) (by omega) (by omega))
  exact Top.finishP (by glue_read_fields)

local macro "prepare_bounds" : tactic => `(tactic|
  (simp only [prepareWrites,parkWrites,childHeaderWrites,planeWrites,copySlotWrites,SlideCopy.area,
    SlideCount.scratch,SlideCopy.ctr,Port.reg,Face.bankArea,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_Ico,show ctl=256 from rfl] at * <;> omega))
local macro "prepare_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; prepare_bounds)
    | (apply park_plane; intro i lo hi; prepare_bounds)))

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· unfold childPrepareArgs childLayoutFields; prepare_reads); (· intro i h; prepare_bounds)))
/-- Copy the plane, populate the selected child's canonical header, and park exactly the seven caller registers. -/
theorem shellChildPrepare {m d} (w : Window) (D : Mat m d) (fp cur src : ℕ)
    (hf : 257<fp) (fe : fp+96≤cur) (fromD : Buffer fp cur src (2*(m*d)))
    (mh : m<w.hi) (dh : d<w.hi) (top : SlidePort.scratchBase (cur+7) (Mapped.shortArgs D) .shortVia<w.hi)
    (wide : ∀ i, bits (SlideWire.word D i)≤(w.env 0).width) :
    ExecutesIn w (code ConditionProgram.prepareChild) (Known (childPrepareArgs D fp cur src (visitSaved fp))) := by
  let s := visitSaved fp
  let child := cur+7
  have se := fromD.ending
  have sf : src+2*(m*d) ≤ fp ∨ fp+96 ≤ src := fromD.separated
  have base : SlidePort.basisBase child=child+96 := rfl
  have cap : SlidePort.changeBase (cur+7) m d=child+96+2*(m*d) := rfl
  let fields := childFieldParts.map code
  have endAt := top
  dsimp only [SlidePort.scratchBase,SlidePort.dataBase,SlidePort.descBase,SlidePort.outputBase,SlidePort.coeffBase] at endAt
  have loc : SlidePort.basisBase child + 2*(m*d) < w.hi := by change SlidePort.changeBase (cur+7) m d < _; omega
  have run : Top.PRule w (.seq (code (SlideMatrices.copyMat 0 55 20 61)) (.seq (readParent 60 151)
    (SlideLink.before fields (seqs [code ConditionProgram.park,readParent 60 14])))) (prepareWrites fp cur m d) (childPrepareArgs D fp cur src s) []
      (SlideFrameCopy.copyFee (2*(m*d))+(3+(90+(24+(3+0))))) := by

    apply Top.beginP
    adv₂ (gluePlane w D fp 0 55 20 61 src (SlidePort.basisBase child)
      hf (fromD.high) (by omega) (by omega) (by decide) (by decide) (Or.inr (by omega))
      (by omega) (by decide) (by decide) (by decide) (by decide) mh dh (by omega) loc wide)
    adv₂ (read_parent_in w fp 60 child 151 hf (by omega) (Top.bitsBelow (by omega)))
    apply Top.advanceListP (fieldsIn w D fp child hf (by omega) mh dh top)
    · unfold childHeaderNeeds childPrepareArgs childLayoutFields; prepare_reads
    · intro i h; prepare_bounds
    apply Top.advanceP (parkIn w fp cur hf fe (by omega))
    · unfold childPrepareArgs savedRegisters; prepare_reads
    · intro i h; prepare_bounds
    adv₂ (read_parent_in w fp 60 child 14 hf (by omega) (Top.bitsBelow (by omega)))
    exact Top.finishP (by slide_read_sources)
  intro u h
  obtain ⟨v,k,st,_⟩ := run u h
  exact ⟨v,k,st⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
