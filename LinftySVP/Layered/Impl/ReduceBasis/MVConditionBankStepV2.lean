import LinftySVP.Layered.Impl.ReduceBasis.MVConditionBank
import LinftySVP.Layered.Impl.ReduceBasis.MVTrace

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ConditionBank
open Algorithm Structured Kit ArrayKernel
open ArrayAudit (Words facts)

def perm : ℕ ≃ ℕ := ⟨number,number,twice,twice⟩
def virtual (m : Memory) : Memory := Finsupp.equivMapDomain perm m
theorem virtual_aligned (m : Memory) : Aligned (virtual m) m := fun _ => rfl

theorem Aligned.unique {a b b' : Memory} (h : Aligned a b) (g : Aligned a b') : b=b' := by
  ext i
  simpa only [twice] using (h (number i)).trans (g (number i)).symm

/-- Ordered effective addresses and charged operands of one instruction. -/
theorem access_aligned (o : I) (u v : Memory) (h : Aligned u v) (fixed : FixedAccess o u) :
    memoryAddresses v ((o.rename slot).lower bank 0).instruction =
      (memoryAddresses u (o.lower bank 0).instruction).map number ∧
    operands v ((o.rename slot).lower bank 0).instruction = operands u (o.lower bank 0).instruction := by
  cases o with
  | load d p =>
    have key : number (u p.val).toNat=(u p.val).toNat := fixed
    have heap : v (u p.val).toNat=u (u p.val).toNat := by simpa only [key] using h (u p.val).toNat
    simp [Named.Op.rename,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,key,slot,h _,heap]
  | store p a =>
    have key : number (u p.val).toNat=(u p.val).toNat := fixed
    simp [Named.Op.rename,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,key,slot,h _]
  | _ => simp [Named.Op.rename,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,slot,h _]

theorem safe_renamed {w : Window} (space : ctl<w.hi) {u v : Memory} (ab : Aligned u v)
    (o : I) (fix : FixedAccess o u) (safe : safeOp w u (o.lower bank 0)) :
    safeOp w v ((o.rename slot).lower bank 0) := by
  obtain ⟨addresses,values⟩ := access_aligned o u v ab fix
  refine ⟨?_,fun z h => safe.2 z (values ▸ h)⟩
  intro j hj
  rw [addresses] at hj
  obtain ⟨i,used,rfl⟩ := List.mem_map.mp hj
  by_cases hi : 24 < i
  · rw [high hi]; exact safe.1 i used
  · have bound := (slot (⟨i,by omega⟩ : R)).isLt
    change number i<256 at bound
    exact bound.trans space

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ConditionBank
