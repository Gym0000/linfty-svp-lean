import LinftySVP.Layered.Impl.ReduceBasis.MVExactChildSeedV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code virtual)
open ArrayAudit (facts)
open private park_rule from LinftySVP.Layered.Impl.ReduceBasis.MVExactParkV3

def savedRegisters (s : Fin 7 → ℤ) :=
  [scalar 14 (s 0),scalar 15 (s 1),scalar 16 (s 2),scalar 17 (s 3),
    scalar 18 (s 4),scalar 19 (s 5),scalar 24 (s 6)]
def savedWords (p : ℕ) (s : Fin 7 → ℤ) :=
  [scalar p (s 0),scalar (p+1) (s 1),scalar (p+2) (s 2),scalar (p+3) (s 3),
    scalar (p+4) (s 4),scalar (p+5) (s 5),scalar (p+6) (s 6)]

def childPrepareArgs {m d} (D : Mat m d) (fp cur src : ℕ) (s : Fin 7 → ℤ) :=
  [reg 14 fp,field fp 0 m,field fp 55 d,field fp 20 src,field fp 5 (half d),
    field fp 40 0,field fp 11 cur,SlideMemory.basis src D]++
    childLayoutFields D fp (cur+7)++savedRegisters s

def prepareWrites (parent cur m d : ℕ) :=
  Face.bankArea ∪ {parent+48} ∪ Finset.Ico cur (SlidePort.changeBase (cur+7) m d)

private theorem saved_words {p s u} (out : SlideMemory.Known (savedWords p s) u) : ParkedControls p s u := by
  intro i
  simp only [savedWords,known_cons,known_nil,and_true,scalar_holds] at out
  obtain ⟨a,b,c,d,e,f,g⟩ := out
  fin_cases i <;> first | assumption | simpa using a

local macro "prepare_bounds" : tactic => `(tactic|
  (simp only [prepareWrites,parkWrites,childHeaderWrites,planeWrites,copySlotWrites,SlideCopy.area,
    SlideCount.scratch,SlideCopy.ctr,Port.reg,Face.bankArea,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_Ico,show ctl=256 from rfl] at * <;> omega))
local macro "prepare_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; prepare_bounds)
    | (apply park_plane; intro i lo hi; prepare_bounds)))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advancePaid $t; (· unfold childPrepareArgs childLayoutFields; prepare_reads); (· intro i h; prepare_bounds)))
private theorem prepare_rule {m d} (D : Mat m d) (fp cur src : ℕ) (s : Fin 7 → ℤ)
    (hf : 257<fp) (fe : fp+96 ≤ cur) (fromD : Buffer fp cur src (2*(m*d))) :
    let child := cur+7
    PaidRule (code ConditionProgram.prepareChild) (prepareWrites fp cur m d)
      (childPrepareArgs D fp cur src s)
      ((reg 14 child::childArgumentFields D child)++[SlideMemory.basis (SlidePort.basisBase child) D]++savedWords cur s)
      (SlideFrameCopy.copyFee (2*(m*d))+(3+(90+(24+(3+0))))) := by
  intro child
  have se := fromD.ending
  have sf : src+2*(m*d) ≤ fp ∨ fp+96 ≤ src := fromD.separated
  have base : SlidePort.basisBase child=child+96 := rfl
  have cap : SlidePort.changeBase (cur+7) m d=child+96+2*(m*d) := rfl
  let fields := childFieldParts.map code
  have setFields : PaidRule (seqs fields) _ _ _ _ := child_fields_uniform D fp child hf (by omega)
  change PaidRule (.seq (code (SlideMatrices.copyMat 0 55 20 61)) (.seq (readParent 60 151)
    (SlideLink.before fields (seqs [code ConditionProgram.park,readParent 60 14])))) _ _ _ _
  apply startPaid
  adv (copy_plane_uniform D fp 0 55 20 61 src (SlidePort.basisBase child)
    hf (fromD.high) (by omega) (by omega) (by decide) (by decide) (Or.inr (by omega)))
  adv (SlideStraightCost.paid (read_parent fp 60 child 151 hf) (show _=some 3 from rfl))
  apply advancePaidList setFields
  · unfold childHeaderNeeds childPrepareArgs childLayoutFields; prepare_reads
  · intro i h; prepare_bounds
  apply advancePaid (SlideStraightCost.paid (park_rule fp cur s hf (by omega)) (show _=some 24 from rfl))
  · unfold childPrepareArgs savedRegisters; prepare_reads
  · intro i h; prepare_bounds
  adv (SlideStraightCost.paid (read_parent fp 60 child 14 hf) (show _=some 3 from rfl))
  exact finishPaid (by unfold childArgumentFields savedWords; prepare_reads)

/-- The canonical short child's complete seed is initialized in the renamed
bank, and all seven actual parent values remain in the seven words below it. -/
theorem prepare_child_uniform {m d} (D : Mat m d) (fp cur src : ℕ) (s : Fin 7 → ℤ)
    (hf : 257<fp) (fe : fp+96 ≤ cur) (fromD : Buffer fp cur src (2*(m*d))) :
    Paid (code ConditionProgram.prepareChild) (prepareWrites fp cur m d)
      (SlideMemory.Known (childPrepareArgs D fp cur src s))
      (fun v => Represents (facts (SlidePort.seed (cur+7) (Mapped.shortArgs D) .shortVia)) (virtual v) ∧
        ParkedControls cur s v) (SlideFrameCopy.copyFee (2*(m*d))+120) := by
  apply (prepare_rule D fp cur src s hf fe fromD).widen (fun _ h => h) _ (by omega)
  intro u h
  obtain ⟨initial,save⟩ := (known_append _ _ _).mp h
  obtain ⟨header,words⟩ := (known_append _ _ _).mp initial
  exact ⟨child_seed_of_fields D (cur+7) (by omega) header words.1,saved_words save⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
