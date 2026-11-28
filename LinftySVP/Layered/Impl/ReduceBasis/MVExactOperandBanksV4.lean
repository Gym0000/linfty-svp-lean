import LinftySVP.Layered.Impl.ReduceBasis.MVExactLLLFrameV4
import LinftySVP.Layered.Impl.ReduceBasis.SlideApplyFrameCharge
import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterFrameFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open RegisterBounds
open FasterSVP.GDD26 (intMatrixRat)

def numericInstructions (t : Text) := fragment ctl (lowered t) 0

structure BankProof (t : Text) where
  tree : Lookup
  size : ℕ
  tested : lookupCheck tree size holesMask 0 (numericInstructions t)=true
  entry : tree.read size 0=matrixEntry

theorem BankProof.sharpen {t D P Q fee} (s : BankProof t) (f : Paid t D P Q fee)
    (matrix : ∀ u, P u → matrixEntry.Holds u) : Paid t (D \ holes) P Q fee := by
  obtain ⟨b,run⟩ := f
  refine ⟨b,fun w fit u h => ?_⟩
  obtain ⟨v,k,st,fund,fr,out⟩ := run w fit u h
  have verified := (lookup_correct s.tree s.size holesMask 0 (numericInstructions t)).trans s.tested
  have entry : (atPC (s.tree.table s.size) 0).Holds u := by
    rw [Lookup.at_table,s.entry]; exact matrix u h
  refine ⟨v,k,st,fund,sharpen_bank_frame fr ?_,out⟩
  intro _ hi
  exact steps_frame st verified entry (hole_bit hi).1 (hole_bit hi).2

private def descriptorProof : BankProof LLL.prepare where
  tree := eval% lookupFor (numericInstructions LLL.prepare) matrixEntry
  size := eval% (numericInstructions LLL.prepare).length+1
  tested := by decide +kernel
  entry := by rfl

private def productProof : BankProof (.seq LLL.prepare SlideApply.code) where
  tree := eval% lookupFor (numericInstructions (.seq LLL.prepare SlideApply.code)) matrixEntry
  size := eval% (numericInstructions (.seq LLL.prepare SlideApply.code)).length+1
  tested := by decide +kernel
  entry := by rfl

private def meterProof : BankProof MV.basisWidth where
  tree := eval% lookupFor (numericInstructions MV.basisWidth) matrixEntry
  size := eval% (numericInstructions MV.basisWidth).length+1
  tested := by decide +kernel
  entry := by rfl

theorem layout_parent (fp ms ds ps m d p : ℕ) (hf : 257<fp) (hp : 257<p) :
    PaidRule (ConditionBank.code (SlideWorkspace.layout ms ds ps)) numericalBank
      [reg 14 fp,field fp ms m,field fp ds d,field fp ps p]
      [reg 194 (LLL.uBase p m d),reg 173 (SizePass.baseR p m d)] 38 := by
  have leaf := descriptorProof.sharpen (SlideStraightCost.paid (SlideDescriptors.prepare p m d) (show _=some 29 from rfl))
    (fun _ h => matrix_holds hp h.1 h.2.1 h.2.2)
  apply Paid.seq (c := 9) (d := 29)
  · apply SlideInstall.keepPaid (basic_parent fp ms ds ps m d p hf) (by decide : basicWrites⊆numericalBank)
      (fun _ h => h) (fun _ _ _ _ out => out)
  · apply leaf.widen _ _ le_rfl
    · intro u h; exact ⟨(scalar_holds ..).mp h.1,(scalar_holds ..).mp h.2.1,(scalar_holds ..).mp h.2.2.1⟩
    · intro u h
      simp only [known_cons,known_nil,and_true,reg,scalar_holds]
      exact ⟨h 34 _ rfl,h 13 _ rfl⟩

def copiedOperands {m d} (B : Mat m d) (U : Change d) (p : ℕ) :=
  [reg 160 m,reg 161 d,reg 164 p,SlideMemory.basis p B,SlideMemory.change (LLL.uBase p m d) U]

theorem product_bank {m d p} (B : Mat m d) (U : Change d) (hp : 257<p) :
    PaidRule (.seq LLL.prepare SlideApply.code) (LLL.owned p m d \ holes) (copiedOperands B U p)
      [SlideMemory.basis (SizePass.baseR p m d) (C5.applyChange B U)]
      (29+SlideApply.productFee m d (width B+width (intMatrixRat U))) := by
  apply productProof.sharpen _ (fun _ h => matrix_holds hp ((scalar_holds ..).mp h.1)
    ((scalar_holds ..).mp h.2.1) ((scalar_holds ..).mp h.2.2.1))
  let xs := [SlideMemory.basis p B,SlideMemory.change (LLL.uBase p m d) U]
  let P (v : Memory) := SlideDescriptors.Described p m d v ∧ SlideMemory.Known xs v
  have room := numericalRoom p m d
  have safe : Safe SlideDescriptors.bank xs := by
    simp only [xs,safe_cons,safe_nil,and_true]
    constructor <;> apply park_plane <;> intro i lo hi <;> simp [SlideDescriptors.bank] <;> omega
  apply Paid.seq (Q := P)
  · apply SlideInstall.keepPaid (SlideStraightCost.paid (SlideDescriptors.prepare p m d) (show _=some 29 from rfl))
      (by intro i hi; simp [LLL.owned,SlideDescriptors.bank] at *; omega)
    · intro u h; exact ⟨(scalar_holds ..).mp h.1,(scalar_holds ..).mp h.2.1,(scalar_holds ..).mp h.2.2.1⟩
    · intro u v h fr out; exact ⟨out,transport safe fr h.2.2.2⟩
  · exact (SlideApply.densePaid hp B U).widen (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩)
      (fun _ h => ⟨h,trivial⟩) le_rfl

theorem meter_bank {m d} (B : Mat m d) (p : ℕ) (hp : 257<p) :
    PaidRule (ConditionBank.code MV.basisWidth) numericalBank (matrixArgs B p)
      [reg 152 (width B)] (matrixFee m d (width B)) := by
  apply meterProof.sharpen (paidMatrix B p hp)
  intro u h
  simp only [matrixArgs,literals,List.cons_append,List.nil_append,known_cons,known_nil,and_true,reg,scalar_holds] at h
  exact matrix_holds hp h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
