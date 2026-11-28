import LinftySVP.Layered.Impl.Merge.Words
import LinftySVP.Layered.Impl.Merge.Machine

/-! Entry and exit of the relocated sampler used inside mergeTest. On exit
the caller distinguishes the exhausted sampler, a discarded pair, and a kept
pair before entering mergeLimit. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Retention
open Algorithm Structured Model Kit Pilot

private def seeded : List Words.Instruction :=
  [.lit 240 49,.lit 241 50,.lit 242 47,.lit 243 123,.lit 244 0,.lit 245 0,.lit 246 0,.lit 247 0,
   .lit 248 0,.lit 249 0,.lit 250 0,.lit 251 0,.lit 252 0,.lit 253 0,.lit 254 0,.lit 255 0,.lit 123 0]

def seedWrites := insert 123 (Finset.Ico 240 256)
def cells := ({49} : Finset ℕ) ∪ ({50} ∪ ({47} ∪ {123}))
def owned := bankFootprint CoordinateDraw.bank 240 ∪ cells

private theorem point {m : Memory} {p : ℕ} {v : ℤ} (h : m p = v) : (p ↦ₕ v) (Heap.slice {p} m) :=
  Heap.slice_congr (by intro i hi; obtain rfl := Finset.mem_singleton.mp hi; exact h)

/-- The 17 real writes initialize the complete 16-register bank and output
cell, independently of their old contents. The caller supplies the three
computed sampler words in its persistent bank. -/
theorem seed_steps (a : Input) (w : Window) (m : Memory) (room : 257 ≤ w.hi)
    (modulus : m 49 = ((q a.n).den : ℕ)) (width : m 50 = (Nat.clog 2 (q a.n).den : ℕ))
    (trials : m 47 = (attempts a.n a.S : ℕ)) :
    let z := evalBlock Machine.seedSampler m
    Steps w (block Machine.seedSampler) m z 17 ∧ SameOutside seedWrites m z ∧
      (Sampler.port a).pre ((q a.n).den,attempts a.n a.S) (Heap.slice owned z) := by
  let c := Sampler.params a
  let z := evalBlock Machine.seedSampler m
  have check : Words.valid w seedWrites seeded m := by
    simp [seeded,Words.valid,Words.Instruction.legal,Words.Instruction.dest,seedWrites]; omega
  obtain ⟨safe,writes,eqn⟩ := Words.trace (show ctl < w.hi by change 256 < _; omega) check
  change safeBlock w Machine.seedSampler m at safe
  change writesIn seedWrites Machine.seedSampler m at writes
  change z = Words.replay seeded m at eqn
  have same := evalBlock_frame writes
  have regs (r : CoordinateDraw.Reg) :
      z (CoordinateDraw.bank.address 240 r) = CoordinateDraw.initialRegs c r := by
    change z (240+r.ctorIdx) = _
    rw [eqn]
    cases r <;> simp [seeded,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Finsupp.update_apply,CoordinateDraw.initialRegs,
      c,Sampler.params,Sampler.address,CoordinateDraw.Reg.ctorIdx]
  have core : Regs CoordinateDraw.bank 240 (CoordinateDraw.initialRegs c)
      (Heap.slice (bankFootprint CoordinateDraw.bank 240) z) := by
    simpa [Regs,bankFootprint] using
      (slice_regs (bank := CoordinateDraw.bank) (holes := ∅) (fun r _ => regs r))
  have output : z 123 = 0 := by
    rw [eqn]; simp [seeded,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value]
  have data : c.cells 0 (Heap.slice cells z) :=
    slice_sep (by decide) (point ((same 49 (by decide)).trans modulus))
      (slice_sep (by decide) (point ((same 50 (by decide)).trans width))
        (slice_sep (by decide) (point ((same 47 (by decide)).trans trials)) (point output)))
  exact ⟨Steps.block _ safe,same,rfl,slice_sep (by decide) core data⟩

def flag : Answer Bool → ℤ
  | .ok true => 1
  | _ => 0

def stop : Answer Bool → ℤ
  | .error e => -((e.ctorIdx+1 : ℕ) : ℤ)
  | .ok _ => 0

def resultWrites : Finset ℕ := {3,66,124,ctl}

/-- Tail of the very same call. Register 3 is positive only for a retained
pair, and register 66 records the random stop only on the zero sampler tag. -/
theorem read_steps (a : Input) (w : Window) (m : Memory) {z : ℕ}
    (room : 257 ≤ w.hi) (unit : m 13 = 1) (tag : m 123 = z)
    (numerator : m 48 = ((q a.n).num.natAbs : ℕ))
    (zw : bits (z : ℤ) ≤ (w.env 0).width)
    (nw : bits ((q a.n).num.natAbs : ℤ) ≤ (w.env 0).width) :
    ∃ u k, Steps w Machine.readSampler m u k ∧ k ≤ 10 ∧ SameOutside resultWrites m u ∧
      u 3 = flag (Sampler.decision a z) ∧ u 66 = stop (Sampler.decision a z) := by
  let num := (q a.n).num.natAbs
  have reg : ctl < w.hi := by change 256 < _; omega
  have oneW : bits (1 : ℤ) ≤ (w.env 0).width := (cast_bits_le (show 1 ≤ w.hi by omega)).trans (by simp [Window.env]; omega)
  have threeW : bits (-3 : ℤ) ≤ (w.env 0).width := (cast_bits_le (show 3 ≤ w.hi by omega)).trans (by simp [Window.env]; omega)
  have zeroW : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have control (u : Memory) : SameOutside resultWrites u (u.update ctl 1) := by
    intro i hi
    have ne : i ≠ ctl := by intro eq; subst i; simp [resultWrites] at hi
    simp [Finsupp.update_apply,ne]
  let zero : Ops := [.const 3 0,.const 66 (-3)]
  have zeroSafe : safeBlock w zero m := by
    simp [zero,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,threeW,zeroW]; omega
  have zeroWrites : writesIn resultWrites zero m := by simp [zero,resultWrites,writesIn,Named.Op.lower,bank,Op.writeAddress]
  cases z with
  | zero =>
    have path := Steps.ifFalse (r := (123 : Fin 256))
      (a := Machine.chain [block [.const 66 0,.sub 124 123 13,.sub 124 48 124],
        .ifPos 124 (Machine.set 3 1) (Machine.set 3 0)])
      (by change ¬0 < m 123; omega) reg (by change bits (m 123) ≤ _; rwa [tag]) (Steps.block _ zeroSafe)
    refine ⟨_,_,path,by decide,(evalBlock_frame zeroWrites).trans (control _),?_,?_⟩ <;>
      simp [Sampler.decision,flag,stop,zero,evalBlock,Op.eval,Named.Op.lower,bank,
        show ctl = 256 by rfl,Finsupp.update_apply]; rfl
  | succ j =>
    let ops : Ops := [.const 66 0,.sub 124 123 13,.sub 124 48 124]
    let v := evalBlock ops m
    have jw : bits (j : ℤ) ≤ (w.env 0).width := (cast_bits_le (Nat.le_succ j)).trans zw
    have val : v 124 = (num : ℤ)-j := by simp [v,ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,tag,unit,numerator,num]
    have status : v 66 = 0 := by simp [v,ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
    have safe : safeBlock w ops m := by
      simp [ops,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
        Finsupp.update_apply,tag,unit,numerator,oneW,zeroW] at *; omega
    have writes : writesIn resultWrites ops m := by simp [ops,resultWrites,writesIn,Named.Op.lower,bank,Op.writeAddress]
    have vw : bits (v 124) ≤ (w.env 0).width := by
      rw [val]
      rcases le_total j num with h | h
      · rw [← Nat.cast_sub h]; exact (cast_bits_le (Nat.sub_le num j)).trans nw
      · rw [← neg_sub (j : ℤ) num,← Nat.cast_sub h]
        change (-(↑(j-num) : ℤ)).natAbs.size ≤ _
        simpa [addressBits,FasterSVP.RAM.bitsN] using (cast_bits_le (Nat.sub_le j num)).trans jw
    have lit (b : ℤ) (bw : bits b ≤ (w.env 0).width) :
        Steps w (Machine.set 3 b) v (v.update 3 b) 1 := by
      apply Steps.atom _ (by intro d e; cases e)
      change (∀ r ∈ [3], r < w.hi) ∧ ∀ x ∈ [b], bits x ≤ _
      simp [bw]; omega
    have cell (b : ℤ) : SameOutside resultWrites v (v.update 3 b) := by
      intro i hi
      have ne : i ≠ 3 := by intro eq; subst i; simp [resultWrites] at hi
      simp [Finsupp.update_apply,ne]
    have on : 0 < m 123 := by rw [tag]; positivity
    have tw : bits (m 123) ≤ (w.env 0).width := tag ▸ zw
    by_cases kept : j < num
    · have branch := Steps.ifTrue (r := (124 : Fin 256)) (b := Machine.set 3 0)
        (by change 0 < v 124; omega) reg vw (lit 1 oneW)
      have path := Steps.ifTrue (r := (123 : Fin 256)) (b := block zero) on reg tw
        ((Steps.block _ safe).seq (branch.seq (Steps.skip w _)))
      exact ⟨_,_,path,by decide,(evalBlock_frame writes).trans (cell _),by simp [Sampler.decision,flag,show (q a.n).num.natAbs = num by rfl,kept],
        by simp [Finsupp.update_apply,Sampler.decision,stop,status,show (q a.n).num.natAbs = num by rfl,kept]⟩
    · have branch := Steps.ifFalse (r := (124 : Fin 256)) (a := Machine.set 3 1)
        (by change ¬0 < v 124; omega) reg vw (lit 0 (Nat.zero_le _))
      have path := Steps.ifTrue (r := (123 : Fin 256)) (b := block zero) on reg tw
        ((Steps.block _ safe).seq (branch.seq (Steps.skip w _)))
      refine ⟨_,_,path,by decide,(evalBlock_frame writes).trans ((cell _).trans (control _)),?_,?_⟩ <;>
        simp [Finsupp.update_apply,Sampler.decision,flag,stop,status,show ctl = 256 by rfl,
          show (q a.n).num.natAbs = num by rfl,kept]
end LinftySVP.Layered.Main.Impl.Merge.Retention
