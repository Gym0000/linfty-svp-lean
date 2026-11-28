import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedIterations
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRoot

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

def registerKeys (xs : List (ℕ × ℤ)) := (xs.map Prod.fst).toFinset

theorem agreeImage {u : Memory} (xs : List (ℕ × ℤ)) (pins : ∀ rz ∈ xs, u rz.1=rz.2) :
    Agree (registerKeys xs) (registerImage xs) u := by
  intro j hj
  induction xs with
  | nil => simp [registerKeys] at hj
  | cons rz xs ih =>
    simp [registerKeys] at hj
    by_cases eq : j=rz.1
    · subst j
      simpa [registerImage] using pins rz (List.mem_cons_self)
    · have rest := ih (fun x hx => pins x (List.mem_cons_of_mem _ hx)) (by simpa [registerKeys] using hj.resolve_left eq)
      simpa [registerImage,Finsupp.update_apply,eq] using rest

noncomputable def blockWords (os : Ops) (xs : List (ℕ × ℤ)) :=
  (scalarTrace (block os) (registerImage xs)).2.width

theorem scalarBlockRun (os : Ops) (xs : List (ℕ × ℤ)) (u : Memory)
    (checked : (UniformVEnum.Scalar.check (block os) (registerKeys xs)).isSome = true)
    (det : ∀ o ∈ os, ∀ d, o.lower bank 0≠.fairBit d) (pins : ∀ rz ∈ xs, u rz.1=rz.2)
    (w : Window) (cap : 257≤w.hi) (wide : blockWords os xs ≤ (w.env 0).width) :
    Steps w (block os) u (evalBlock os u) os.length := by
  obtain ⟨v,k,path⟩ := scalar_run (block os) _ u _ checked (agreeImage xs pins) w cap wide
  let b := blockBudget os u
  have ref := Steps.block os (safeOfFit os u det b.window b.fits_window)
  obtain rfl : v=evalBlock os u := uniqueMemory path ref
  exact (SlideFuel.count_unique path ref) ▸ path

theorem emptyTimesIn (i k len : R) (body : Text) (ik : i.val ≠ k.val) (il : i.val ≠ len.val)
    (hi : 46 < i.val) (hk : 46 < k.val) :
    FragmentIn (MV.times i k len body) (cursors i k)
      (fun u => u len.val=0 ∧ u 44=0 ∧ u 45=1) (fun _ => True) ⟨5,257,1⟩ := by
  have loop := FragmentIn.times i k len body 0 0 257 1 (fun _ _ => True) ∅ ik il hi hk
    (by simp) (by simp) (by simp) (fun _ _ _ _ _ => trivial) le_rfl (by decide) (fun j => Fin.elim0 j)
  rw [Finset.union_empty] at loop
  exact loop.weaken (fun _ h => ⟨trivial,h⟩) (fun _ => id)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
