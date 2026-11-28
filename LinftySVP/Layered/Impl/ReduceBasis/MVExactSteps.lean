import LinftySVP.Layered.Impl.ReduceBasis.MVSeed
import LinftySVP.Layered.Impl.ReduceBasis.MVPopFold
import LinftySVP.Layered.Impl.ReduceBasis.MVRank
import LinftySVP.Algorithm.TimeCap

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel MVTrace
open ArrayAudit (facts)
open private ArrayKernel.after_halt from LinftySVP.Layered.Impl.ReduceBasis.ArrayFrame

/-- A live return cannot pass the first following halt in the comparison placement. -/
private theorem steps_le {w w' : Window} {t m u u' k j}
    (x : Steps w t m u k) (y : Steps w' t m u' j) : k≤j := by
  by_contra tooLate
  have early : j<k := by omega
  let s : State := ⟨0,m,false,0,0⟩
  let f := fragment ctl (lowered t) 0
  let prog := f++[.halt]
  have placed : At prog 0 f := (At.self prog).left
  have stop : prog[(lowered t).size]?=some .halt := by
    rw [show (lowered t).size=f.length from (fragment_length ..).symm]; simp [prog]
  obtain ⟨a,_,_,liveA,first⟩ := x s rfl
  obtain ⟨b,_,pc,liveB,second⟩ := y s rfl
  have p : b.pc=(lowered t).size := by simpa [s] using pc
  have after := ArrayKernel.after_halt (second prog rfl placed _ le_rfl).run (liveB rfl) (p ▸ stop) early
  have eq : PMF.pure a=PMF.pure (b.advance 1 b.pc b.mem true) := (first prog rfl placed _ le_rfl).run.symm.trans after
  have same : a=b.advance 1 b.pc b.mem true := (PMF.mem_support_pure_iff _ _).mp (eq ▸ (by simp : a∈(PMF.pure a).support))
  have live := liveA rfl
  rw [same] at live
  contradiction

theorem unique_steps {w w' : Window} {t m u u' k j} (x : Steps w t m u k) (y : Steps w' t m u' j) : k=j :=
  Nat.le_antisymm (steps_le x y) (steps_le y x)

theorem Physical.exact_steps {t m u} (h : Physical t m u) : ∃ b : Budget, ∀ w, b.fits w → Steps w t m u b.steps := by
  obtain ⟨b,run⟩ := h
  obtain ⟨k,actual,_⟩ := run b.window b.fits_window
  refine ⟨{b with steps := k},fun w fit => ?_⟩
  obtain ⟨j,path,_⟩ := run w fit
  exact unique_steps path actual ▸ path

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
