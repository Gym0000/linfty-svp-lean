import LinftySVP.Layered.Impl.ReduceBasis.MVExactModelV2
import LinftySVP.Layered.Impl.ReduceBasis.MVExactTailV2
import LinftySVP.Layered.Impl.ReduceBasis.MVConditionRestoreV2
import LinftySVP.Layered.Impl.ReduceBasis.MVConditionShortRenamedV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5
open ArrayAudit (facts)
open ConditionBank SlideShort

theorem packed_directory {u rp zp top} (qs : List Query)
    (packed : SlideDurable.Packed u qs rp zp) (rh : 257 < rp) (zh : 257 < zp)
    (re : rp+5*qs.length ≤ top) (ze : zp+SlidePort.wordsUsed qs ≤ top) :
    DirectoryBelow top rp qs u := by
  induction qs generalizing rp zp with
  | nil => intro i; exact Fin.elim0 i
  | cons q qs ih =>
    have ds : SlideDurable.size q = q.rank+2*q.rows*q.rank := rfl
    have re' : rp+5+5*qs.length ≤ top := by
      simpa [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using re
    have ze' : zp+SlideDurable.size q+SlidePort.wordsUsed qs ≤ top := by
      simpa [SlideDurable.used_cons,Nat.add_assoc] using ze
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change RecordBelow top rp q u
      obtain ⟨head,coeff,basis⟩ := packed.1
      refine ⟨zp+q.rank,zp,rh,by omega,by omega,?_,zh,?_,head,basis,coeff⟩ <;> omega
    · simpa [Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using (ih packed.2 (by omega) (by omega) re' ze') j

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
