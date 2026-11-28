import LinftySVP.WordRAM.CompilerProgram
import LinftySVP.WordRAM.ABIOutputLocated
import LinftySVP.WordRAM.CompilerLink

/-! # Transport of the charged core law through its actual output program -/

set_option Elab.async false

noncomputable section

namespace LinftySVP.WordRAM.Compiler.ABI

open FasterSVP.GDD26.WordRAM FasterSVP.GDD26.Lib.Binary.Machine

private theorem bind_on_support {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have hz : p a = 0 := by simpa only [PMF.mem_support_iff, not_not] using ha
    simp [hz]

theorem charged_bind (w capacity coreTime outputTime : ℕ) (p : PMF State)
    (q : State → PMF State) (decode : State → Algorithm.Memory)
    (reference : PMF Algorithm.Memory) (hlaw : p.map decode = reference)
    (hcore : ∀ t ∈ p.support, t.time ≤ coreTime ∧ t.peak ≤ w * capacity)
    (houtput : ∀ t ∈ p.support, ∀ u ∈ (q t).support,
      u.halted = true ∧ readOutput u.mem = Algorithm.readBits (decode t) ∧
        u.time ≤ t.time + outputTime ∧ u.peak ≤ max t.peak (w * capacity)) :
    ((p.bind q).map (fun t => readOutput t.mem) = reference.map Algorithm.readBits) ∧
      ∀ t ∈ (p.bind q).support, t.halted = true ∧ t.time ≤ coreTime + outputTime ∧
        t.peak ≤ w * capacity := by
  constructor
  · rw [PMF.map_bind]
    calc
      _ = p.bind (fun t => PMF.pure (Algorithm.readBits (decode t))) := by
        apply bind_on_support
        intro t ht
        apply map_eq_pure_of_support
        intro u hu
        exact (houtput t ht u hu).2.1
      _ = reference.map Algorithm.readBits := by
        change p.bind (PMF.pure ∘ (fun t => Algorithm.readBits (decode t))) = _
        rw [PMF.bind_pure_comp]
        have h := congrArg (PMF.map Algorithm.readBits) hlaw
        simpa only [PMF.map_comp, Function.comp_def] using h
  · intro t ht
    obtain ⟨u, hu, ht⟩ := (PMF.mem_support_bind_iff _ _ _).mp ht
    have hq := houtput u hu t ht
    have hp := hcore u hu
    exact ⟨hq.1, by omega, hq.2.2.2.trans (max_le hp.2 le_rfl)⟩

theorem serializer_inputs (P : SourceProgram) (initial : Algorithm.State)
    (steps cells L initialDigits w : ℕ) (p : PMF State)
    (hlaw : p.map (fun t => Memory.decode tableBase cells t.mem) =
      (Algorithm.run P steps initial).map (fun t => t.mem))
    (hboundary : ∀ t ∈ p.support,
      Boundary P (Source.normalize P initial) steps cells L initialDigits
        (arenaCapacity cells initialDigits steps L) t)
    (hout : ∀ t ∈ (Algorithm.run P steps initial).support,
      Algorithm.WellFormedBuffer t.mem ∧ (t.mem 0).toNat < cells)
    (hw : requiredWidth (program P) (arenaCapacity cells initialDigits steps L) ≤ w)
    (hw5 : 5 ≤ w) (t : State) (ht : t ∈ p.support) :
    ABIOutput.Inputs (Memory.decode tableBase cells t.mem) cells w
      (arenaCapacity cells initialDigits steps L) t.mem := by
  have hbdy := hboundary t ht
  have hmem : Memory.decode tableBase cells t.mem ∈
      ((Algorithm.run P steps initial).map (fun u => u.mem)).support := by
    rw [← hlaw]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩
  obtain ⟨u, hu, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
  have hou := hout u hu
  rw [he] at hou
  obtain ⟨k, hk, _, hfront⟩ := hbdy.2.2
  exact ⟨hbdy.1.memory, hou.1, hou.2, hbdy.2.1, arena_registers .., arena_table ..,
    arena_frontier cells _ steps L k _ hk hfront, capacity_fits _ _ hw, hw5⟩

theorem pipeline_spec (w capacity I K F : ℕ) (prologue core serializer : W.Program)
    (initial s : State) (decode : State → Algorithm.Memory) (reference : PMF Algorithm.Memory)
    (hinput : W.run w (Link.program prologue core serializer) I initial =
      PMF.pure (Link.enter prologue.length (prologue.length + core.length) s))
    (hfree : core.OracleFree) (hsafe : Link.PrefixSafe w core K s)
    (hhalt : ∀ t ∈ (W.run w core K s).support, t.halted = true)
    (hlaw : (W.run w core K s).map decode = reference)
    (hcore : ∀ t ∈ (W.run w core K s).support, t.time ≤ I + K ∧ t.peak ≤ w * capacity)
    (houtput : ∀ t ∈ (W.run w core K s).support,
      ∀ u ∈ (W.run w (Link.program prologue core serializer) F
        (Link.enter prologue.length (prologue.length + core.length) t)).support,
      u.halted = true ∧ readOutput u.mem = Algorithm.readBits (decode t) ∧
        u.time ≤ t.time + F ∧ u.peak ≤ max t.peak (w * capacity)) :
    ((W.run w (Link.program prologue core serializer) (I + K + F) initial).map
      (fun t => readOutput t.mem) = reference.map Algorithm.readBits) ∧
      ∀ t ∈ (W.run w (Link.program prologue core serializer) (I + K + F) initial).support,
        t.halted = true ∧ t.time ≤ I + K + F ∧ t.peak ≤ w * capacity := by
  have hlinked := Link.prologue_core_serializer w prologue core serializer I K F initial s
    hinput hfree hsafe hhalt (fun t ht u hu => (houtput t ht u hu).1)
  change W.run w (Link.program prologue core serializer) (I + K + F) initial = _ at hlinked
  have htotal := charged_bind w capacity (I + K) F (W.run w core K s)
    (fun t => W.run w (Link.program prologue core serializer) F
      (Link.enter prologue.length (prologue.length + core.length) t)) decode reference
    hlaw hcore houtput
  rw [← hlinked] at htotal
  exact htotal

end LinftySVP.WordRAM.Compiler.ABI
