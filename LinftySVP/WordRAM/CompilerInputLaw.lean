import LinftySVP.WordRAM.CompilerInputPrologue

noncomputable section

namespace LinftySVP.WordRAM.Compiler.Input

open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

/-- A deterministic prefix executes with its pure law in an arbitrary random
caller. A nonhalted endpoint guarantees that no earlier fetch was past the
prefix. This lemma does not require the caller suffix to be deterministic. -/
theorem prefix_run_pmf (w : ℕ) (small C : Program) (hd : small.Deterministic)
    (hc : CallCodeAt C 0 small) (fuel : ℕ) :
    ∀ s, ((stepFn w noOracle small)^[fuel] s).halted = false →
      WordRAM.run w C fuel s = PMF.pure ((stepFn w noOracle small)^[fuel] s) := by
  induction fuel with
  | zero => intro s hs; rfl
  | succ n ih =>
    intro s hs
    have hhs : s.halted = false := by
      cases hh : s.halted with
      | false => rfl
      | true =>
        rw [iterate_halted w noOracle small (n + 1) s hh] at hs
        exact hh.symm.trans hs
    have hnext : (stepFn w noOracle small s).halted = false := by
      cases hh : (stepFn w noOracle small s).halted with
      | false => rfl
      | true =>
        rw [Function.iterate_succ_apply, iterate_halted w noOracle small n _ hh] at hs
        exact hh.symm.trans hs
    have hp : s.pc < small.length := by
      by_contra hn
      have hz : small[s.pc]? = none := List.getElem?_eq_none (by omega)
      simp [stepFn, hhs, hz] at hnext
    have hlookup := hc s.pc hp
    simp only [Nat.zero_add] at hlookup
    have he : WordRAM.step w C s = WordRAM.step w small s := by
      simp only [WordRAM.step, stepO, hhs, Bool.false_eq_true, ↓reduceIte, hlookup]
    have hstep : WordRAM.step w C s = PMF.pure (stepFn w noOracle small s) := by
      rw [he]
      exact stepO_eq_pure_stepFn w noOracle small hd s
    change (WordRAM.step w C s).bind (WordRAM.run w C n) = _
    rw [hstep, PMF.pure_bind, ih _ (by simpa only [Function.iterate_succ_apply] using hs)]
    simp only [Function.iterate_succ_apply]

/-- Full exact PMF law and resources for the charged standard input ABI,
including when the continuation contains random instructions. -/
theorem run_pmf (x : List Bool) (cells w next : ℕ) (post : Program)
    (hw5 : 5 ≤ w) (hxc : x.length < cells)
    (hw : capacity cells (3 + x.length.bits.length) < 2 ^ w) :
    ∃ t, WordRAM.run w (program next ++ post) (steps x.length) (init w (loadInput x)) = PMF.pure t ∧
      t.pc = next ∧ t.halted = false ∧ t.time = steps x.length ∧
      t.peak ≤ w * capacity cells (3 + x.length.bits.length) ∧
      usedCells t.mem ≤ capacity cells (3 + x.length.bits.length) ∧
      MemoryInvariant cells (Algorithm.loadBits x) t.mem ∧
      t.mem (ar 112) = 3 + x.length.bits.length ∧ t.mem (ar sourcePC) = 0 := by
  let t := (stepFn w noOracle (program next))^[steps x.length] (init w (loadInput x))
  have ht := run x cells w next [] hw5 hxc hw
  simp only [List.append_nil] at ht
  refine ⟨t, ?_, ht⟩
  apply prefix_run_pmf w (program next) (program next ++ post) (program_plain next).1
    (by
      intro j hj
      simpa only [Nat.zero_add] using List.getElem?_append_left (l₂ := post) hj)
    (steps x.length) (init w (loadInput x)) ht.2.1

end LinftySVP.WordRAM.Compiler.Input
