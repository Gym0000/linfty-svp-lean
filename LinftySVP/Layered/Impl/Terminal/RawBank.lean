import LinftySVP.Layered.Impl.Terminal.RawLoops

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Kit
open private target from LinftySVP.Layered.Impl.Terminal.RawLoops

def noCoin : Named.Op (Fin 256) → Bool
  | .fairBit _ => false
  | _ => true

theorem raw_block (ops : Ops) (m : Memory) (fixed : ops.all noCoin=true) :
    RawPath (block ops) m (evalBlock ops m) ops.length := by
  apply RawPath.block
  intro op h d
  have yes := List.all_eq_true.mp fixed op h
  cases op <;> simp_all [noCoin,Named.Op.lower]

theorem block_frame {D : Finset ℕ} (ops : Ops) (m : Memory) (checked : registerOnly D (block ops)=true) :
    SameOutside D m (evalBlock ops m) := by
  apply evalBlock_frame
  induction ops generalizing m with
  | nil => trivial
  | cons op ops ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp checked
    exact ⟨by cases op <;> simpa [registerOnly,target,Named.Op.lower,bank,Op.writeAddress] using h,ih _ t⟩

theorem raw_loadSlot (dst : Fin 256) (slot s : ℕ) (m : Memory) (sp : m 244=s) (lo : 257 < s) :
    let u := evalBlock (Machine.loadSlot dst slot) m
    SameOutside ({dst.val,245}:Finset ℕ) m u ∧ u dst.val=m (s+slot) := by
  have off : ((s : ℤ)+slot).toNat=s+slot := by omega
  have hp : s+slot ≠ 245 := by omega
  exact ⟨block_frame _ _ (by simp [Machine.loadSlot,Layered.block,registerOnly,target]),
    by simp [Machine.loadSlot,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,sp,off,hp]⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination
