import LinftySVP.WordRAM.CompilerProgram
import LinftySVP.WordRAM.CompilerPrefix
import LinftySVP.WordRAM.CompilerInputLaw
import LinftySVP.WordRAM.ABIOutputLocated
import LinftySVP.WordRAM.CompilerIOCompose
import LinftySVP.WordRAM.CompilerIOInput

/-! # A single charged standard-input, compiled-core, standard-output program

The instruction list is independent of the input and of all resource proof
parameters. Both ABI conversions execute inside the same target program.
-/

-- Each phase transport is checked before elaborating its concrete use.
set_option Elab.async false

noncomputable section

namespace LinftySVP.WordRAM.Compiler.ABI

open FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary.Machine

def exit (P : SourceProgram) : ℕ := 92 + (Compiler.program P).length

private structure CodeImage (P : SourceProgram) where
  code : Program
  specification : code =
    Link.program (Input.program 92) (Compiler.program P) (ABIOutputLocated.code (exit P))

private opaque codeImage (P : SourceProgram) : CodeImage P :=
  ⟨Link.program (Input.program 92) (Compiler.program P) (ABIOutputLocated.code (exit P)), rfl⟩

def program (P : SourceProgram) : Program := (codeImage P).code

theorem program_eq (P : SourceProgram) : program P =
    Link.program (Input.program 92) (Compiler.program P) (ABIOutputLocated.code (exit P)) :=
  (codeImage P).specification
def outputAllowance (cells : ℕ) : ℕ := 13 * cells.bits.length + 52 + 13 * cells

theorem program_oracleFree (P : SourceProgram) : (program P).OracleFree := by
  rw [program_eq]
  exact Link.program_oracleFree (Input.program 92) (Compiler.program P)
    (ABIOutputLocated.code (exit P)) (Input.program_plain 92).2
    (Compiler.program_oracleFree P) (ABIOutputLocated.code_plain _).2

theorem output_work (m : Algorithm.Memory) (cells : ℕ) (h : (m 0).toNat < cells) :
    ABIOutput.work m ≤ outputAllowance cells := by
  have hs : (m 0).toNat.bits.length ≤ cells.bits.length := by
    simpa only [Nat.size_eq_bits_len] using Nat.size_le_size h.le
  dsimp [ABIOutput.work, outputAllowance]
  omega

theorem input_capacity (cells n steps L : ℕ) (hn : n < cells) :
    Input.capacity cells (3 + n.bits.length) ≤ arenaCapacity cells (3 + n.bits.length) steps L := by
  rw [Input.capacity_input_eq n cells hn]
  have ht := arena_table cells (3 + n.bits.length) steps L
  have hr := arena_registers cells (3 + n.bits.length) steps L
  dsimp [tableBase, ar, laneAddr] at ht hr
  exact max_le (by omega) (by omega)

/-- Standard output has the exact source law. Time includes both real ABI
conversions and every compiled core instruction; space includes the complete
continuous descriptor table, all retained digits and both buffers. -/
theorem spec (P : SourceProgram) (x : List Bool) (steps cells L w : ℕ)
    (hb : SourceBounds P (Source.normalize P (Algorithm.init (Algorithm.loadBits x))) steps cells L)
    (hh : ∀ t ∈ (Algorithm.run P steps (Algorithm.init (Algorithm.loadBits x))).support,
      t.halted = true)
    (hout : ∀ t ∈ (Algorithm.run P steps (Algorithm.init (Algorithm.loadBits x))).support,
      Algorithm.WellFormedBuffer t.mem ∧ (t.mem 0).toNat < cells)
    (hx : x.length < cells) (hw5 : 5 ≤ w)
    (hw : requiredWidth (Compiler.program P)
      (arenaCapacity cells (3 + x.length.bits.length) steps L) ≤ w) :
    let fuel := Input.steps x.length + steps * timeAllowance L + outputAllowance cells
    ((W.run w (program P) fuel (init w (loadInput x))).map (fun t => readOutput t.mem) =
      (Algorithm.run P steps (Algorithm.init (Algorithm.loadBits x))).map
        (fun t => Algorithm.readBits t.mem)) ∧
      ∀ t ∈ (W.run w (program P) fuel (init w (loadInput x))).support,
        t.halted = true ∧ t.time ≤ fuel ∧
          t.peak ≤ w * arenaCapacity cells (3 + x.length.bits.length) steps L := by
  have hinputB := input_capacity cells x.length steps L hx
  let post := Link.relocateProgram (Compiler.program P) 92 (exit P) ++ ABIOutputLocated.code (exit P)
  have hC : (program P) = Input.program 92 ++ post := by
      simp only [program_eq, Link.program, Input.program_length, post, exit, List.append_assoc]
  obtain ⟨s, harun, hsRep, hatime, hapeak, halive, haf, hspc⟩ :=
    input_entry P x cells w (exit P) post hw5 hx (hinputB.trans_lt (capacity_fits _ _ hw))
  rw [← hC] at harun
  have hc := compiled_run P (Algorithm.init (Algorithm.loadBits x)) steps cells L
    (3 + x.length.bits.length) w hb hh hw s hsRep (halive.trans hinputB) haf.le
  have hsafe : Link.PrefixSafe w (Compiler.program P) (steps * timeAllowance L) s := by
      apply Control.prefixSafe P w (steps * timeAllowance L) s
      · rw [hspc, program_length]
        exact Nat.zero_lt_succ _
      · intro t ht
        exact (hc.2 t ht).1.1.memory.one
  have hcoreH : ∀ t ∈ (W.run w (Compiler.program P) (steps * timeAllowance L) s).support, t.halted = true :=
    fun t ht => (hc.2 t ht).2.1
  have hserialCode : CallCodeAt (program P) (exit P) (ABIOutputLocated.code (exit P)) := by
      simpa only [program_eq, Input.program_length, exit] using
        Link.serializer_at (Input.program 92) (Compiler.program P) (ABIOutputLocated.code (exit P))
  have hserial (t : State) (ht : t ∈ (W.run w (Compiler.program P) (steps * timeAllowance L) s).support) :
      ABIOutput.Inputs (Memory.decode tableBase cells t.mem) cells w (arenaCapacity cells (3 + x.length.bits.length) steps L) t.mem := by
      exact serializer_inputs P (Algorithm.init (Algorithm.loadBits x)) steps cells L
        (3 + x.length.bits.length) w (W.run w (Compiler.program P) (steps * timeAllowance L) s) hc.1
        (fun u hu => (hc.2 u hu).1) hout hw hw5 t ht
  have hserSpec (t : State) (ht : t ∈ (W.run w (Compiler.program P) (steps * timeAllowance L) s).support)
      (u : State) (hu : u ∈ (W.run w (program P) (outputAllowance cells) (Link.enter 92 (exit P) t)).support) :
      u.halted = true ∧ readOutput u.mem = Algorithm.readBits (Memory.decode tableBase cells t.mem) ∧
      u.time ≤ t.time + (outputAllowance cells) ∧ u.peak ≤ max t.peak (w * (arenaCapacity cells (3 + x.length.bits.length) steps L)) := by
      have hi := hserial t ht
      have ho := ABIOutputLocated.spec_of_le _ cells w (arenaCapacity cells (3 + x.length.bits.length) steps L) (exit P) (outputAllowance cells) (program P) hserialCode
        (Link.enter 92 (exit P) t) hi (by simp [Link.enter, hcoreH t ht]) rfl
        (output_work _ cells hi.length) u hu
      exact ⟨ho.1, ho.2.1, ho.2.2.1.trans (Nat.add_le_add_left (output_work _ cells hi.length) _), ho.2.2.2⟩
  have hcoreResources (u : State) (hu : u ∈ (W.run w (Compiler.program P) (steps * timeAllowance L) s).support) :
      u.time ≤ Input.steps x.length + (steps * timeAllowance L) ∧ u.peak ≤ w * (arenaCapacity cells (3 + x.length.bits.length) steps L) := by
      have huR := (hc.2 u hu).2
      have hsp : s.peak ≤ w * (arenaCapacity cells (3 + x.length.bits.length) steps L) := hapeak.trans (Nat.mul_le_mul_left w hinputB)
      exact ⟨by simpa only [hatime] using huR.2.1, huR.2.2.trans (max_le hsp le_rfl)⟩
  have hinput : W.run w (Link.program (Input.program 92) (Compiler.program P)
      (ABIOutputLocated.code (exit P))) (Input.steps x.length) (init w (loadInput x)) =
      PMF.pure (Link.enter (Input.program 92).length
        ((Input.program 92).length + (Compiler.program P).length) s) := by
      simpa only [program_eq, Input.program_length, exit] using harun
  have htotal := pipeline_spec w (arenaCapacity cells (3 + x.length.bits.length) steps L) (Input.steps x.length) (steps * timeAllowance L) (outputAllowance cells)
    (Input.program 92) (Compiler.program P) (ABIOutputLocated.code (exit P))
    (init w (loadInput x)) s (fun t => Memory.decode tableBase cells t.mem)
    ((Algorithm.run P steps (Algorithm.init (Algorithm.loadBits x))).map (fun t => t.mem))
    hinput (Compiler.program_oracleFree P) hsafe hcoreH hc.1 hcoreResources (by
      intro t ht u hu
      have hCeq : (program P) = Link.program (Input.program 92) (Compiler.program P)
          (ABIOutputLocated.code (exit P)) := program_eq P
      change u ∈ (W.run w (Link.program (Input.program 92) (Compiler.program P)
        (ABIOutputLocated.code (exit P))) (outputAllowance cells) (Link.enter (Input.program 92).length
        ((Input.program 92).length + (Compiler.program P).length) t)).support at hu
      rw [← hCeq] at hu
      rw [Input.program_length] at hu
      exact hserSpec t ht u hu)
  simpa only [program_eq, PMF.map_comp, Function.comp_def] using htotal

end LinftySVP.WordRAM.Compiler.ABI
