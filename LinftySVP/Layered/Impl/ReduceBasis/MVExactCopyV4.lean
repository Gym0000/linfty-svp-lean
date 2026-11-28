import LinftySVP.Layered.Impl.ReduceBasis.MVExactInitialV3
import LinftySVP.Layered.Impl.ReduceBasis.SlideCopyPlaneFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

def copySlotWrites (dst n : ℕ) := ({155,161,164,166} : Finset ℕ) ∪ SlideCopy.area dst n

local macro "copy_bounds" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [copySlotWrites,SlideCopy.area,SlideCount.scratch,
    SlideCopy.ctr,Port.reg,show ctl=256 from rfl] at * <;> omega))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advancePaid $t; (· slide_read_sources <;> apply (park_scalar ..).mpr <;> simp <;> omega); (· intro q h; dsimp only [E]; copy_bounds)))
/-- The numerical copy loop uses the same registers in both banks. Only the
three loads of its frame arguments use the relocated parent pointer. -/
theorem copy_slots_uniform {n} (x : Fin n → ℤ) (fp ns ss ts src dst : ℕ)
    (hf : 257<fp) (hs : 257<src) (hd : 257<dst) (sep : dst ≤ src ∨ src+n≤dst) :
    PaidRule (code (SlideCopy.fromSlots ns ss ts)) (copySlotWrites dst n)
      [reg 14 fp,field fp ns n,field fp ss src,field fp ts dst,⟨src,n,x⟩]
      [⟨dst,n,x⟩] (9+SlideCopy.stepFee n) := by
  let E := copySlotWrites dst n
  have leaf : PaidRule SlideCopy.code (SlideCopy.area dst n)
      [reg 161 n,reg 164 src,reg 166 dst,⟨src,n,x⟩] [⟨dst,n,x⟩] (SlideCopy.stepFee n) := by
    apply SlideInstall.keepPaid (SlideCopy.paid x src dst) (fun _ => id)
    · intro u h
      exact ⟨(scalar_holds ..).mp h.1,(scalar_holds ..).mp h.2.1,(scalar_holds ..).mp h.2.2.1,
        hs,hd,sep,h.2.2.2.1⟩
    · intro _ _ _ _ data; exact ⟨data,trivial⟩
  change PaidRule (seqs [readParent ns 161,readParent ss 164,readParent ts 166,SlideCopy.code]) E _ _ _
  rw [show 9+SlideCopy.stepFee n = 3+(3+(3+(SlideCopy.stepFee n+0))) by omega]
  apply startPaid
  apply advancePaid (SlideStraightCost.paid (read_parent fp ns n 161 hf) (show _=some 3 from rfl))
  · slide_read_sources
  · intro q h; dsimp only [E]; copy_bounds
  adv (SlideStraightCost.paid (read_parent fp ss src 164 hf) (show _=some 3 from rfl))
  adv (SlideStraightCost.paid (read_parent fp ts dst 166 hf) (show _=some 3 from rfl))
  apply advancePaid leaf
  · slide_read_sources
    all_goals first
      | (apply (park_scalar ..).mpr; simp)
      | (intro i; change src+i.val ∉ _; simp <;> omega)
  · exact Finset.subset_union_right
  exact finishPaid (by slide_read_sources)

def planeWrites (fp dst n : ℕ) := ({152,153,155,fp+48} : Finset ℕ) ∪ copySlotWrites dst n

theorem copy_plane_uniform {m d} (B : Mat m d) (fp ms ds ss ts src dst : ℕ)
    (hf : 257<fp) (hs : 257<src) (hd : 257<dst)
    (apart : src+2*(m*d)≤fp+48 ∨ fp+48<src) (si : ss≠48) (ti : ts≠48)
    (sep : dst ≤ src ∨ src+2*(m*d)≤dst) :
    PaidRule (code (SlideMatrices.copyMat ms ds ss ts)) (planeWrites fp dst (2*(m*d)))
      [reg 14 fp,field fp ms m,field fp ds d,field fp ss src,field fp ts dst,SlideMemory.basis src B]
      [SlideMemory.basis dst B] (SlideFrameCopy.copyFee (2*(m*d))) := by
  let n := 2*(m*d)
  have cost : SlideFrameCopy.copyFee n = 11+(9+SlideCopy.stepFee n) := by
    simp [SlideFrameCopy.copyFee,SlideCopy.stepFee]; omega
  change PaidRule (.seq (code (SlideWorkspace.twoWords 48 ms ds)) (code (SlideCopy.fromSlots 48 ss ts))) _ _ _ _
  rw [show 2*(m*d)=n from rfl,cost]
  apply startPaid
  apply advancePaid (SlideStraightCost.paid (two_parent fp 48 ms ds m d hf) (show _=some 11 from rfl))
  · slide_read_sources
  · exact Finset.subset_union_left
  apply SlideInstall.keepPaid (copy_slots_uniform (SlideWire.word B) fp 48 ss ts src dst hf hs hd sep) Finset.subset_union_right
  · intro u h
    apply Journal.read h
    change Journal.Reads _ [reg 14 fp,field fp 48 (2*(m*d)),field fp ss src,field fp ts dst,SlideMemory.basis src B]
    slide_read_sources
    all_goals first
      | (apply (park_scalar ..).mpr; simp <;> omega)
      | (apply park_plane; intro i lo hi; simp <;> omega)
  · intro _ _ _ _ h; exact h

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
