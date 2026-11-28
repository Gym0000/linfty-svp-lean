import LinftySVP.Layered.Impl.ReduceBasis.MVLayerLoop
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerPorts

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel MVTrace
open ArrayAudit (Words facts)
set_option maxRecDepth 12000

theorem loop_path {m r B V p s vp tb n a} (h : @Frame m r B V p s vp tb n a) (f i : ℕ) (A : Table (r+1))
    (tab : Slots.At A tb a) (cap : A.size=n) (ops pk : ℕ) (idx : a index.val=(i : ℤ))
    (fuel : a remaining.val=(f : ℤ)) (cash : Ledger a ops pk) :
    let result := C5.layers B V f i A
    ∃ u, Physical loop a u ∧ SameOutside (loopWrites tb m r n) a u ∧ Frame B V p s vp tb n u ∧ Slots.At result.out tb u ∧
      result.out.size=n ∧ Ledger u (ops+result.localOps) (max pk result.peak) := by
  intro result
  cases f with
  | succ k =>
    obtain ⟨b,run,fr,frame,tab,size,paid⟩ := repeat_path h k i A tab cap ops pk idx fuel cash
    exact ⟨b,Physical.yes (r := remaining) (by rw [fuel]; positivity) run,fr,frame,tab,size,paid⟩
  | zero =>
    have incRun := Physical.instruction (inc ledger) a (by simp [inc,Named.Op.lower])
    let u := ((inc ledger).lower bank 0 |>.eval a false).update ctl 1
    have fr : SameOutside {216,ctl} a u := ((SameOutside.refl _ _).update (by decide : 216∈({216,ctl} : Finset ℕ)) _).update (by decide) 1
    have keep := h.keep (H := ∅) (fr.mono Finset.subset_union_left) (by decide) (by simp) (by decide)
    have num : a 216=(ops : ℤ) := cash.1
    refine ⟨u,Physical.no (r := remaining) (by rw [fuel]; decide) incRun,
      fr.mono ((show ({216,ctl} : Finset ℕ)⊆loopRegs by decide).trans Finset.subset_union_left),keep,
      tab.keep fr (by decide),cap,?_,?_⟩
    · simp [result,C5.layers,C5.paid,u,ledger,inc,one,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,
        num,h.base.literals.2.1]
    · simpa [result,C5.layers,C5.paid] using (fr _ (by decide)).trans cash.2

theorem end_bounds (tb m r n : ℕ) : Gram.limit (scratch tb m (r+1) n) m (r+1)≤top tb m (r+1) n ∧
    Enum.past (scratch tb m (r+1) n) m r≤top tb m (r+1) n := by
  refine ⟨le_max_left ..,?_⟩
  apply (show Enum.past (scratch tb m (r+1) n) m r=scratch tb m (r+1) n+2*r+2*m+2^r*(r+1)+2^r*r by
    simp [Enum.past,Enum.valuesBase,Enum.firstSlot]; ring).le.trans
  simpa [top] using (le_max_right (Gram.limit (scratch tb m (r+1) n) m (r+1)) (scratch tb m (r+1) n+2*r+2*m+2^r*(r+1)+2^r*r))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
