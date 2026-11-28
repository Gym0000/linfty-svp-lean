import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortWindowV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactProductV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReceiveV3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code virtual)
open ArrayAudit (facts)

def longArgs {m d} (D : Mat m d) (parent cur src old pk : ℕ) (saved : Fin 7 → ℤ) :=
  canonicalInputs D parent cur src ++ [field parent 40 0,field parent 12 old,field parent 13 pk] ++ savedRegisters saved

def parkedState {m d} (D : Mat m d) (parent cur old pk : ℕ) (saved : Fin 7 → ℤ) (u : Memory) :=
  let a := Mapped.shortArgs D
  let child := cur+7
  Represents (facts (SlidePort.seed child a .shortVia)) (virtual u) ∧ ParkedControls cur saved u ∧
    SlideMemory.Known (parentReturnFields parent old pk (SlidePort.descBase child m d) (SlidePort.scratchBase child a .shortVia)) u

def longOpeningWrites (parent cur m d : ℕ) :=
  (volumeWrites parent cur m d ∪ layoutWrites parent) ∪ prepareWrites parent cur m d

def longOpeningFee {m d} (D : Mat m d) :=
  (SlideGram.frameSteps D (half d)+157)+(SlideFrameCopy.copyFee (2*(m*d))+120)

theorem long_opening {m d} (D : Mat m d) (parent cur src old pk : ℕ) (saved : Fin 7 → ℤ)
    (hf : 257<parent) (fe : parent+96 ≤ cur) (fromD : Buffer parent cur src (2*(m*d))) (ad : SlideOracleV2.Admissible D) :
    Paid (.seq (code ConditionProgram.canonicalLayout) (code ConditionProgram.prepareChild))
      (longOpeningWrites parent cur m d) (SlideMemory.Known (longArgs D parent cur src old pk saved))
      (parkedState D parent cur old pk saved) (longOpeningFee D) := by
  let child := cur+7
  let work := SlidePort.scratchBase child (Mapped.shortArgs D) .shortVia
  let hold := parentReturnFields parent old pk (SlidePort.descBase child m d) work
  let pre := longArgs D parent cur src old pk saved
  have sh := fromD.high
  have se := fromD.ending
  have sf : src+2*(m*d) ≤ parent ∨ parent+96 ≤ src := fromD.separated
  let mid := childPrepareArgs D parent cur src saved ++ hold
  apply Paid.seq (Q := SlideMemory.Known mid)
  · apply SlideInstall.keepPaid (canonical_layout_uniform D parent cur src hf fe fromD ad) Finset.subset_union_left
    · intro u h; exact ((known_append _ _ _).mp ((known_append _ _ _).mp h).1).1
    · intro u v h fr out
      have entry : Journal.At (.entry pre) u := fun x hx => known_of_mem h hx
      apply Journal.read (Journal.record entry fr out)
      simp only [mid,pre,hold,childPrepareArgs,longArgs,canonicalInputs,savedRegisters,childLayoutFields,parentReturnFields,List.cons_append,List.nil_append]
      slide_read_sources
      all_goals first
        | (apply (park_scalar ..).mpr; simp [volumeWrites,layoutWrites,numericalBank,Face.bankArea,RegisterBounds.holes] <;> omega)
        | (apply park_plane; intro i lo hi; simp [volumeWrites,layoutWrites,numericalBank,Face.bankArea,RegisterBounds.holes] <;> omega)
  · apply SlideInstall.keepPaid (prepare_child_uniform D parent cur src saved hf fe fromD) Finset.subset_union_right
      (fun _ h => ((known_append _ _ _).mp h).1)
    intro u v h fr out
    refine ⟨out.1,out.2,transport (xs := hold) ?_ fr ((known_append _ _ _).mp h).2⟩
    simp only [hold,parentReturnFields,safe_cons,safe_nil,and_true,field,park_scalar]
    simp [prepareWrites,Face.bankArea]; omega

def afterShortWrites (parent child top : ℕ) :=
  (Face.bankArea ∪ Finset.Ico child top) ∪ (receiveHeadWrites ∪ restoreWrites ∪ receiveWrites parent)
def longResult {m d} (D : Mat m d) (parent cur old pk : ℕ) (saved : Fin 7 → ℤ) (v : Memory) :=
  let a := Mapped.shortArgs D
  let child := cur+7
  let s := shortVia (@basicMV) D (half d)
  let dst := SlidePort.outputBase child m d
  let dir := SlidePort.descBase child m d
  let work := SlidePort.scratchBase child a .shortVia
  Controls saved v ∧ SlideMemory.Known (receivedParent parent old pk s.localOps s.peak dst s.calls.length dir work) v ∧
    SlideInstall.Data s.out dst v ∧ DurableDir child work dir s.calls v

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
