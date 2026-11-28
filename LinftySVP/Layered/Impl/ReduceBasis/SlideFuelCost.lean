import LinftySVP.Layered.Impl.ReduceBasis.SlideFuel

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFuel
open Algorithm Structured Kit ArrayKernel C5
open private ArrayKernel.after_halt from LinftySVP.Layered.Impl.ReduceBasis.ArrayFrame

/-- A live placed return has a unique first exit step. At the fragment end
append halt, so any strictly later time is already halted. -/
theorem count_unique {t : Text} {u v₁ v₂ : Memory} {w₁ w₂ : Window} {k j : ℕ}
    (x : Steps w₁ t u v₁ k) (y : Steps w₂ t u v₂ j) : k=j := by
  let s : State := ⟨0,u,false,0,0⟩
  let f := fragment ctl (lowered t) 0
  let prog := f++[.halt]
  have placed : At prog 0 f := (At.self prog).left
  have stop : prog[(lowered t).size]?=some .halt := by
    rw [show (lowered t).size=f.length from (fragment_length ..).symm]
    simp [prog]
  obtain ⟨a,_,ap,alive,first⟩ := x s rfl
  obtain ⟨b,_,bp,blive,last⟩ := y s rfl
  have ar := (first prog rfl placed _ le_rfl).run
  have br := (last prog rfl placed _ le_rfl).run
  have pa : a.pc=(lowered t).size := by simpa [s] using ap
  have pb : b.pc=(lowered t).size := by simpa [s] using bp
  have impossible {x y : State} {i n} (xr : Algorithm.run prog i s=PMF.pure x)
      (yr : Algorithm.run prog n s=PMF.pure y) (live : x.halted=false) (endPC : x.pc=(lowered t).size)
      (running : y.halted=false) (lt : i<n) : False := by
    have gone := ArrayKernel.after_halt xr live (endPC ▸ stop) lt
    have eq := gone.symm.trans yr
    have mem : x.advance 1 x.pc x.mem true ∈ (PMF.pure y).support := by rw [←eq]; simp
    have same := (PMF.mem_support_pure_iff _ _).mp mem
    have halt := congrArg (fun u : State => u.halted) same
    rw [running] at halt
    contradiction
  exact le_antisymm (le_of_not_gt (impossible br ar (blive rfl) pb (alive rfl)))
    (le_of_not_gt (impossible ar br (alive rfl) pa (blive rfl)))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFuel
