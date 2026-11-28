import LinftySVP.WordRAM.CompilerInputLaw
import LinftySVP.WordRAM.CompilerLink
import LinftySVP.WordRAM.CompilerState

/-! # The charged input endpoint in the linked core's logical coordinates -/

set_option Elab.async false

noncomputable section

namespace LinftySVP.WordRAM.Compiler.ABI

open FasterSVP.GDD26.WordRAM FasterSVP.GDD26.Lib.Binary.Machine

theorem input_entry (P : SourceProgram) (x : List Bool) (cells w exit : ℕ)
    (post : W.Program) (hw5 : 5 ≤ w) (hx : x.length < cells)
    (hw : Input.capacity cells (3 + x.length.bits.length) < 2 ^ w) :
    ∃ s : State,
      W.run w (Input.program 92 ++ post) (Input.steps x.length) (init w (loadInput x)) =
        PMF.pure (Link.enter 92 exit s) ∧
      Represents P cells (Source.normalize P (Algorithm.init (Algorithm.loadBits x))) s ∧
      s.time = Input.steps x.length ∧
      s.peak ≤ w * Input.capacity cells (3 + x.length.bits.length) ∧
      usedCells s.mem ≤ Input.capacity cells (3 + x.length.bits.length) ∧
      s.mem (ar 112) = 3 + x.length.bits.length ∧ s.pc = 0 := by
  obtain ⟨a, harun, hapc, hah, hatime, hapeak, halive, hamem, haf, hapcNative⟩ :=
    Input.run_pmf x cells w 92 post hw5 hx hw
  let s : State := { a with pc := 0 }
  have henter : Link.enter 92 exit s = a := by
    cases a with
    | mk pc mem halted time peak =>
      change pc = 92 at hapc
      change halted = false at hah
      subst pc
      subst halted
      rfl
  refine ⟨s, ?_, ?_, hatime, hapeak, halive, haf, rfl⟩
  · rw [henter]
    exact harun
  · refine ⟨hamem, ?_, ?_, ?_, ?_⟩
    · simpa [s, Source.normalize, Algorithm.init, FasterSVP.RAM.init] using hapcNative
    · simp [Source.normalize, Algorithm.init, FasterSVP.RAM.init]
    · simp [s, Source.normalize, Algorithm.init, FasterSVP.RAM.init, label]
    · simpa [s, Source.normalize, Algorithm.init, FasterSVP.RAM.init] using hah

end LinftySVP.WordRAM.Compiler.ABI
