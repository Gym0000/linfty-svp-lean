import LinftySVP.WordRAM.CompilerStep

/-! # The fair-bit opcode in the assembled stopped execution

The stopping distribution includes the emitted private-register reset, the
machine's actual fair-bit instruction, descriptor writes and native source-PC
update. Both branches return at the next assembled instruction boundary.
-/

noncomputable section

namespace LinftySVP.WordRAM.Compiler

open Multiword
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM FasterSVP.GDD26.WordRAM.Compose
open FasterSVP.GDD26.Lib.Binary FasterSVP.GDD26.Lib.Binary.Machine
open FasterSVP.GDD26.WordRAM.LibWordSize.Compile

def random_step (P : SourceProgram) (cells L w capacity : ℕ)
    (source : Source.Configuration) (s : State)
    (hi : StepInputs P cells L w capacity source s)
    (destination : ℕ) (hlookup : P[source.pc]? = some (.randBit destination)) :
    StepWitness P cells L w capacity source s := by
  apply Classical.choice
  have hd : destination < cells := hi.bounds _ hlookup
  have hpclt : source.pc < P.length := (List.getElem?_eq_some_iff.mp hlookup).1
  have hnpc : min P.length (source.pc + 1) = source.pc + 1 :=
    Nat.min_eq_right (by omega)
  have hnext : source.pc + 1 < 2 ^ w := lt_of_le_of_lt (by omega) hi.source_pc
  have hactive : s.halted = false := hi.representation.halted.trans hi.active
  have hc := instruction_at P source.pc _ hlookup
  change CallCodeAt (program P) (label P source.pc)
    ((clearPrivate.seq ((randomBit destination).seq
      (setNative sourcePC (source.pc + 1)))).code
      (label P source.pc) (label P (source.pc + 1))) at hc
  have hcClear := body_first hc
  have hcTail := body_second hc
  have hcRandom := body_first hcTail
  have hcNext := body_second hcTail
  rw [randomBit_body] at hcRandom
  have hcCoin := body_first hcRandom
  have hcSuffix := body_second hcRandom
  have trClear := clearPrivate_trace w capacity _ _ (program P) hcClear s.mem
    hi.representation.memory.one hi.live hi.registers
  obtain ⟨clean, hrunClear, hcleanpc, hcleanh, hcleanmem, hcleantime, hcleanpeak⟩ :=
    trace_run_pmf trClear s hi.representation.physical_pc hactive rfl
  have hclean : RandomInputs destination cells w capacity source.mem clean.mem := by
    rw [hcleanmem]
    exact ⟨reset_invariant cells source.mem s.mem hi.representation.memory, hd,
      trClear.bound hi.live, hi.registers, hi.table, hi.words⟩
  let pcCoin := label P source.pc + clearPrivate.size
  let pcSuffix := pcCoin + 2
  let sampled := fun bit => Call.bitResult w (ar coinRegister) pcSuffix clean bit
  let c := randomCoin destination cells w capacity source.mem hi.registers
  have hsample (bit : Bool) :
      (2, sampled bit) ∈ (c.law pcCoin pcSuffix clean).support := by
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨bit, by simp [coin], rfl⟩
  have hrunCoin : run w (program P) 2 clean = coin.map sampled := by
    have h := c.correct pcCoin pcSuffix (program P) clean 2 hclean hcleanpc hcleanh
      hcCoin (by exact le_rfl)
    change run w (program P) 2 clean =
      (coin.map fun bit => (2, sampled bit)).bind
        (fun z => run w (program P) (2 - z.1) z.2) at h
    rw [PMF.bind_map] at h
    change run w (program P) 2 clean = coin.bind (PMF.pure ∘ sampled) at h
    rw [PMF.bind_pure_comp] at h
    exact h
  have hbranches (bit : Bool) : ∃ t : State,
      run w (program P) 17 (sampled bit) = PMF.pure t ∧
      Represents P cells
        ⟨source.pc + 1, source.mem.update destination (if bit then 1 else 0), false⟩ t ∧
      usedCells t.mem ≤ capacity ∧
      t.mem (ar 112) = s.mem (ar 112) ∧
      t.time = s.time + 1110 ∧ t.peak ≤ max s.peak (w * capacity) := by
    have hm := randomCoin_mid destination cells w capacity source.mem hi.registers
      pcCoin pcSuffix clean hclean (2, sampled bit) (hsample bit)
    have hlive := c.live pcCoin pcSuffix clean hclean hclean.live
      (2, sampled bit) (hsample bit)
    have hresource := c.resources pcCoin pcSuffix clean hclean (2, sampled bit) (hsample bit)
    have hcoin : (sampled bit).mem (ar coinRegister) = if bit then 1 else 0 := by
      simp [sampled, Call.bitResult, State.advance]
    obtain ⟨out, trSuffix, hout, hfront, _⟩ := random_suffix_trace destination cells w capacity
      pcSuffix (pcCoin + (randomBit destination).size) bit source.mem (sampled bit).mem
        (program P) hcSuffix hm.1.memory hd hcoin hlive hi.registers hi.table hi.words
    have hpcReg : ar sourcePC < capacity := by
      have hr := hi.registers
      dsimp [ar, sourcePC, laneAddr] at hr ⊢
      omega
    have trNext := set_native_trace w capacity _ (label P (source.pc + 1))
      sourcePC (source.pc + 1) (program P) hcNext out hout.one
        (trSuffix.bound hlive) hpcReg hnext
    have tr : Trace w (program P) capacity
        (randomSuffixWrites destination ∪ {ar sourcePC}) pcSuffix (sampled bit).mem
        17 (label P (source.pc + 1)) (out.update (ar sourcePC) (source.pc + 1)) := by
      exact (trSuffix.weaken Finset.subset_union_left).trans
        (trNext.weaken Finset.subset_union_right)
    obtain ⟨t, ht, htpc, hth, htm, httime, htpeak⟩ :=
      trace_run_pmf tr (sampled bit) rfl rfl rfl
    refine ⟨t, ht, ⟨?_, ?_, by change source.pc + 1 ≤ P.length; omega, htpc, hth⟩,
      ?_, ?_, ?_, ?_⟩
    · rw [htm]
      exact invariant_update cells sourcePC (source.pc + 1) _ out hout (by decide)
    · rw [htm]
      simp
    · rw [htm]
      exact tr.bound hlive
    · rw [htm]
      simp only [Finsupp.update_apply, ar_eq_ar,
        show 112 ≠ sourcePC by decide, ↓reduceIte, hfront]
      change (clean.mem.update (ar coinRegister) (if bit then 1 else 0)) (ar 112) = _
      simp only [Finsupp.update_apply, ar_eq_ar,
        show 112 ≠ coinRegister by decide, ↓reduceIte, hcleanmem]
      exact reset_reserved s.mem 112 (Or.inl (by decide))
    · have hb := hresource.1
      dsimp only at hb
      omega
    · exact htpeak.trans (max_le
        (hresource.2.trans (max_le hcleanpeak (le_max_right _ _))) (le_max_right _ _))
  let finish : Bool → State := fun bit => Classical.choose (hbranches bit)
  have hfinish (bit : Bool) := Classical.choose_spec (hbranches bit)
  have hrun : run w (program P) 1110 s = coin.map finish := by
    change runO w noOracle (program P) (1091 + (2 + 17)) s = _
    rw [runO_add]
    change (run w (program P) 1091 s).bind (run w (program P) (2 + 17)) = _
    rw [hrunClear, PMF.pure_bind]
    change runO w noOracle (program P) (2 + 17) clean = _
    rw [runO_add]
    change (run w (program P) 2 clean).bind (run w (program P) 17) = _
    rw [hrunCoin, PMF.bind_map]
    apply congrArg (PMF.bind coin)
    funext bit
    exact (hfinish bit).1
  have hn : 1110 ≤ timeAllowance L := by dsimp [timeAllowance]; omega
  refine ⟨{
    law := coin.map (fun bit => (1110, finish bit))
    within := ?_
    represents := ?_
    live := ?_
    frontier := ?_
    source_law := ?_
    time := ?_
    peak := ?_
    correct := ?_ }⟩
  · intro z hz
    obtain ⟨bit, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact hn
  · intro z hz
    obtain ⟨bit, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have hr := (hfinish bit).2.1
    change Represents P cells (decodeState cells (finish bit)) (finish bit)
    rw [hr.decode]
    exact hr
  · intro z hz
    obtain ⟨bit, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact (hfinish bit).2.2.1
  · intro z hz
    obtain ⟨bit, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact ((hfinish bit).2.2.2.1).le.trans (Nat.le_add_right _ _)
  · simp only [PMF.map_comp, Function.comp_def, Source.step, hi.active,
      Bool.false_eq_true, ↓reduceIte, hlookup]
    apply congrArg (PMF.map · coin)
    funext bit
    simpa only [Source.advance, hnpc] using
      ((hfinish bit).2.1).decode P cells _ (finish bit)
  · intro z hz
    obtain ⟨bit, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact (hfinish bit).2.2.2.2.1
  · intro z hz
    obtain ⟨bit, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact (hfinish bit).2.2.2.2.2
  · intro fuel hf
    have hfuel : 1110 ≤ fuel := hn.trans hf
    change runO w noOracle (program P) fuel s = _
    conv_lhs => rw [show fuel = 1110 + (fuel - 1110) by omega, runO_add]
    change (run w (program P) 1110 s).bind (run w (program P) (fuel - 1110)) = _
    rw [hrun]
    simp only [PMF.bind_map, Function.comp_def]

end LinftySVP.WordRAM.Compiler
