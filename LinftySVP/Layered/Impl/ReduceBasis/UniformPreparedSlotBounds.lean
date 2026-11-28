import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedWordBounds
import LinftySVP.Layered.Impl.ReduceBasis.MVSlotState

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV

theorem loadAtIn (dst ptr : R) (p T X : ℕ) (z : ℤ) (cap : 257≤T) (address : p<T) (pw : p.size≤X) (zw : bits z≤X) :
    FragmentIn (op (.load dst ptr)) {dst.val}
      (fun a => a ptr.val=(p:ℤ) ∧ a p=z) (fun b => b dst.val=z) ⟨1,T,X⟩ := by
  rintro w fit a ⟨base,stored⟩
  have high := cap.trans fit.1
  have safe : safeOp w a ((Named.Op.load dst ptr).lower bank 0) := by
    simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,base,stored,dst.isLt.trans high,
      ptr.isLt.trans high,address.trans_le fit.1,show addressBits p ≤ _ from pw.trans fit.2,zw.trans fit.2]
  refine ⟨_,_,(Steps.atom _ (by simp [Named.Op.lower]) safe),le_rfl,?_,?_⟩
  · simpa [Named.Op.lower,bank,Op.eval] using SameOutside.update_singleton a dst.val (a (a ptr.val).toNat)
  · simp [Named.Op.lower,bank,Op.eval,base,stored]

theorem slotEntryIn (dst idx : R) (p d j T X : ℕ) (ne : idx.val≠48) (cap : 257≤T)
    (addrW : T.size≤X) (top : p+j*(d+1)≤T) (dim : d+1≤T) (index : j≤T) :
    FragmentIn (Slots.entry dst idx) {48,dst.val}
      (fun a => a table.val=(p:ℤ) ∧ a rank.val=(d:ℤ) ∧ a idx.val=(j:ℤ) ∧ a 45=1)
      (fun b => b dst.val=(Slots.atIndex p d j:ℤ)) ⟨3,T,X⟩ := by
  apply flatWithSpec _ (fun a h => Slots.entry_path p d j a dst idx ne h.1 h.2.1 h.2.2.1 h.2.2.2)
  rintro w room wide a ⟨tab,rk,ix,oneA⟩
  change a 186=_ at tab
  change a 161=_ at rk
  have read (n : ℕ) (le : n≤T) : bits (n:ℤ) ≤ (w.env 0).width := (Nat.size_le_size le).trans (addrW.trans wide)
  have reg (q : R) := q.isLt.trans (cap.trans room)
  have succW : bits ((d:ℤ)+1)≤(w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using read (d+1) dim
  have prodW : bits ((j:ℤ)*(d+1))≤(w.env 0).width := by
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using read (j*(d+1)) (by omega)
  simp [Slots.entry,addr,one,table,rank,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
    operands,Finsupp.update_apply,ne,tab,rk,ix,oneA,reg dst,reg idx,
    show addressBits d≤_ from read d (by omega),show addressBits j≤_ from read j index,
    show addressBits p≤_ from read p (by omega),show bits (1:ℤ)≤_ from read 1 (by omega),succW,prodW] <;> omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
