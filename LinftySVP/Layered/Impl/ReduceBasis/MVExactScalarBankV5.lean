import LinftySVP.Layered.Impl.ReduceBasis.MVExactSmallCopyV5
import LinftySVP.Layered.Impl.ReduceBasis.MVExactInputFrontV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory RegisterBounds
open ConditionBank (code)

/-- With an empty abstract table, a successful instruction check needs no
entry register bounds. This covers the two scalar meters with no heap stores. -/
def keepsWithoutEntry (t : Text) (mask : ℕ) := lookupCheck (.leaf {}) 0 mask 0 (numericInstructions t)

theorem word_kept {t mask} (pass : keepsWithoutEntry t mask=true) {w u v j} (st : Steps w t u v j)
    {i : ℕ} (small : i≤256) (bit : Nat.testBit mask i=true) : v i=u i := by
  apply steps_frame st ((lookup_correct (.leaf {}) 0 mask 0 (numericInstructions t)).trans pass) _ small bit
  rw [Lookup.at_table]
  intro a _ k hit
  cases k <;> simp [Lookup.read,Facts.get,Facts.mask] at hit

theorem scalar_bank {t D P Q fee} (pass : keepsWithoutEntry t holesMask=true) (f : Paid t D P Q fee) :
    Paid t (D \ holes) P Q fee := by
  obtain ⟨b,go⟩ := f
  refine ⟨b,fun w fit u h => ?_⟩
  obtain ⟨v,j,st,pay,fr,out⟩ := go w fit u h
  exact ⟨v,j,st,pay,sharpen_bank_frame fr (fun _ hi => word_kept pass st (hole_bit hi).1 (hole_bit hi).2),out⟩

private theorem vectorKeeps : keepsWithoutEntry (MV.coeffWidth 170 139) holesMask=true := by decide +kernel
private theorem chargeKeeps : keepsWithoutEntry MV.charge holesMask=true := by decide +kernel
private theorem queryKeepsWork : keepsWithoutEntry SlideQuery.chargeCode (2^218)=true := by decide +kernel

theorem small_charge_frame {m d} (D : Mat m d) (z : Coeff d) (work dst pk : ℕ) (hw : 257<work) (hd : 257<dst) :
    PaidRule (code SlideQuery.chargeCode) (numericalBank.erase 218)
      (matrixArgs D work++[reg 170 dst,coeff dst z,reg 216 0,reg 217 pk])
      [reg 216 (arithmeticFee (width D+zwidth z)),reg 217 (max pk (width D+zwidth z))] (queryMeterFee D z) := by
  obtain ⟨b,run⟩ := small_charge D z work dst pk hw hd
  refine ⟨b,fun w fit u h => ?_⟩
  obtain ⟨v,j,st,pay,fr,out⟩ := run w fit u h
  refine ⟨v,j,st,pay,?_,out⟩
  intro i outside
  by_cases e : i=218
  · subst i
    exact word_kept queryKeepsWork (t := SlideQuery.chargeCode) st (by decide) (by decide)
  · exact fr i (fun hit => outside (Finset.mem_erase.mpr ⟨e,hit⟩))

theorem vector_bank {d} (z : Coeff d) (p : ℕ) (hp : 257<p) :
    PaidRule (code (MV.coeffWidth 170 139)) numericalBank (vectorArgs p z)
      [reg 139 (zwidth z)] (vectorFee d (zwidth z)) :=
  scalar_bank vectorKeeps (paidVector z p hp)

theorem raw_charge_bank (n old pk : ℕ) : PaidRule (code MV.charge) numericalBank
    (literals++[reg 154 n,reg 216 old,reg 217 pk]) [reg 216 (old+arithmeticFee n),reg 217 (max pk n)] 11 :=
  scalar_bank chargeKeeps (SlideStraightCost.paid (chargeMeter n old pk) rfl)

local macro "scalar_bounds" : tactic => `(tactic|
  (simp [numericalBank,Face.bankArea,RegisterBounds.holes,literalWrites,widthWrites,show ctl=256 from rfl] at * <;> omega))
local macro "scalar_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; scalar_bounds)
    | (apply parkCoeff; intro i lo hi; scalar_bounds)))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advancePaid $t; (· scalar_reads); (· intro i h; scalar_bounds)))
theorem vector_parent {d} (z : Coeff d) (fp ds ps os p : ℕ) (hf : 257<fp) (hp : 257<p) :
    PaidRule (code (SlideWorkspace.coeffWidth ds ps os)) (widthWrites fp os)
      [reg 14 fp,field fp ds d,field fp ps p,coeff p z] [field fp os (zwidth z)]
      (3+(3+(3+(vectorFee d (zwidth z)+(3+0))))) := by
  change PaidRule (seqs [MV.constants,readParent ds 161,readParent ps 170,code (MV.coeffWidth 170 139),
    writeParent os 139]) _ _ _ _
  apply startPaid
  apply advancePaid (SlideStraightCost.paid setRegs (show _=some 3 from rfl))
  · slide_read_sources
  · intro i h; scalar_bounds
  adv (SlideStraightCost.paid (read_parent fp ds d 161 hf) (show _=some 3 from rfl))
  adv (SlideStraightCost.paid (read_parent fp ps p 170 hf) (show _=some 3 from rfl))
  apply advancePaid (vector_bank z p hp)
  · unfold vectorArgs literals; scalar_reads
  · exact Finset.subset_insert ..
  adv (SlideStraightCost.paid (write_parent fp os (zwidth z) 139 (by decide)) (show _=some 3 from rfl))
  exact finishPaid (by scalar_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
