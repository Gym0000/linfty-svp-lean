import LinftySVP.Layered.WordRAMSpec
import LinftySVP.WordRAM.CompilerIO
import LinftySVP.Layered.Assembly.FinalMain
import LinftySVP.Layered.Enumeration.Assembly.Final

/-! # The two main theorems on the randomized word RAM

The verified log-cost programs of Theorems 1.1 and 1.2 are compiled by the verified
compiler `LinftySVP.WordRAM.Compiler.ABI` (`ABI.spec`, CompilerIO.lean). The compiled
programs satisfy the word-RAM specifications of `WordRAMSpec.lean`
(`w = Θ(n + log bits(B))`, `C·3ⁿ·poly` word instructions and dense bits, success ≥ 2/3),
and compilation preserves the output law (`CompiledOutputLawSpec`).

Sections 1–2 give the general lemmas and the master transfer through `ABI.spec`.
Sections 3–4 apply it to the two programs and also prove the relational output-law
statements. -/

noncomputable section
namespace LinftySVP.Layered.WordRAMFinal

open LinftySVP LinftySVP.Algorithm LinftySVP.Layered.WordRAMSpec
open FasterSVP.GDD26 FasterSVP.GDD26.WordRAM
open FasterSVP.GDD26.Lib.Binary.Machine (ar)
open LinftySVP.WordRAM LinftySVP.WordRAM.Compiler

/-! ## 1. Key general lemmas for `ABI.spec` premises and `wordSize` arithmetic -/

/-- Any `WellFormedBuffer` endpoint of a `SourceBounds` run with `x.length < cells` automatically
satisfies `(t.mem 0).toNat < cells`: cell `(t.mem 0).toNat` holds tag `1` or `2` (`≠ 0`), whereas
`SourceBounds.prefix_range` forces all cells `≥ cells` to be `0`. -/
theorem wellFormed_header_lt_cells (P : SourceProgram) (x : List Bool) (steps cells L : ℕ)
    (hb : SourceBounds P (Source.normalize P (Algorithm.init (Algorithm.loadBits x))) steps cells L)
    (hx : x.length < cells)
    (t : Algorithm.State)
    (ht : t ∈ (Algorithm.run P steps (Algorithm.init (Algorithm.loadBits x))).support)
    (hwf : Algorithm.WellFormedBuffer t.mem) :
    (t.mem 0).toNat < cells := by
  have hrange : ∀ a, cells ≤ a → t.mem a = 0 := hb.prefix_range steps le_rfl _
    (by rw [← Source.run_law]; exact (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩)
  rcases Nat.eq_zero_or_pos (t.mem 0).toNat with h0 | hpos
  · omega
  · by_contra hge
    have htag := hwf.2 ⟨(t.mem 0).toNat - 1, by omega⟩
    rw [show 1 + ((t.mem 0).toNat - 1) = (t.mem 0).toNat by omega, hrange _ (by omega)] at htag
    omega

/-- `Nat.size (n + S + 1) ≤ n + Nat.size S + 1` for all `n, S : ℕ`, ensuring that
`requiredWidth_exponential`'s `degree * Nat.size (n + S + 1)` term fits inside `wordSize c n S`. -/
theorem size_X_le_base (n S : ℕ) : Nat.size (n + S + 1) ≤ n + Nat.size S + 1 := by
  have := n.lt_two_pow_self; have := Nat.lt_size_self S
  have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_right n (Nat.size S))
  have := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_add_left (Nat.size S) n)
  apply Nat.size_le.mpr; rw [pow_succ]; omega

/-- Padding fuel past an all-halting horizon leaves `WordRAM.run` identically unchanged. -/
theorem wordram_run_fuel_mono (w : ℕ) (Q : WProgram) (s : FasterSVP.GDD26.WordRAM.State)
    {fuel fuel' : ℕ} (hle : fuel ≤ fuel')
    (hh : ∀ t ∈ (FasterSVP.GDD26.WordRAM.run w Q fuel s).support, t.halted = true) :
    FasterSVP.GDD26.WordRAM.run w Q fuel' s = FasterSVP.GDD26.WordRAM.run w Q fuel s := by
  rw [show fuel' = fuel + (fuel' - fuel) by omega]
  unfold FasterSVP.GDD26.WordRAM.run
  rw [runO_add]
  conv_rhs => rw [← PMF.bind_pure (runO w noOracle Q fuel s)]
  ext u; refine tsum_congr fun t => ?_
  by_cases ht : t ∈ (FasterSVP.GDD26.WordRAM.run w Q fuel s).support
  · rw [runO_halted w noOracle Q (fuel' - fuel) t (hh t ht)]
  · simp [show runO w noOracle Q fuel s t = 0 by simpa [FasterSVP.GDD26.WordRAM.run, PMF.mem_support_iff] using ht]

private theorem toOuterMeasure_eq_map {α β : Type*} (μ : PMF α) (g : α → β)
    (P : α → Prop) (S : Set β) (h : ∀ a ∈ μ.support, P a ↔ g a ∈ S) :
    μ.toOuterMeasure {a | P a} = (μ.map g).toOuterMeasure S := by
  classical
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · simp [Set.indicator_apply, h a ha]
  · simp [Set.indicator_apply, show μ a = 0 by simpa [PMF.mem_support_iff] using ha]

private theorem pow_mul_le {a : Main.Input} {c d k : ℕ} (hk : d ≤ k) :
    c * 3 ^ a.n * a.X ^ d ≤ c * 3 ^ a.n * a.X ^ k :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right a.positive hk)

private theorem one_le_expPoly (a : Main.Input) (d : ℕ) : 1 ≤ 3 ^ a.n * a.X ^ d :=
  Nat.mul_pos (Nat.one_le_pow a.n 3 (by decide)) (Nat.one_le_pow d a.X a.positive)

/-- Generic `Window.env` polynomial width bound: whenever `u.hi ≤ C_c * 3^n * X^d_c` and
`u.width ≤ D_w * X^d_w`, `((u).env lim).width` is bounded by `D_L * X^d_L` (with zero `3^n` factor). -/
theorem window_env_width_poly
    (win : Main.Input → Main.Window) (lim C_c d_c D_w d_w : ℕ)
    (hhi : ∀ a : Main.Input, (win a).hi ≤ C_c * 3 ^ a.n * a.X ^ d_c)
    (hwid : ∀ a : Main.Input, (win a).width ≤ D_w * a.X ^ d_w) :
    ∃ D_L d_L : ℕ, ∀ a : Main.Input, ((win a).env lim).width ≤ D_L * a.X ^ d_L := by
  let M := C_c + lim + 1
  let K := addressBits M + d_c + 5
  refine ⟨D_w + K + 2, max d_w 1, fun a => ?_⟩
  have h1 := one_le_expPoly a d_c
  have hmax : max (win a).hi lim ≤ exponentialPolyBound M d_c a.n a.S := by
    unfold exponentialPolyBound
    have := hhi a
    exact (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans (by dsimp [M]; nlinarith)
  have hab : addressBits (max (win a).hi lim) ≤ addressBits M + 2 * a.n + d_c * addressBits a.X + 2 :=
    (Nat.size_le_size hmax).trans (Implementation.exponentialPolyBound_addressBits M d_c a.n a.S)
  have hszX : addressBits a.X ≤ a.X := Nat.size_le.mpr a.X.lt_two_pow_self
  have hnX : a.n ≤ a.X := by unfold Main.Input.X; omega
  have hab_lin : addressBits (max (win a).hi lim) ≤ K * a.X := by dsimp [K]; nlinarith
  have hw1 : (win a).width ≤ D_w * a.X ^ max d_w 1 :=
    (hwid a).trans (Nat.mul_le_mul_left D_w (Nat.pow_le_pow_right a.positive (le_max_left _ _)))
  have hw2 : addressBits (max (win a).hi lim) ≤ K * a.X ^ max d_w 1 :=
    hab_lin.trans (by simpa only [pow_one] using Nat.mul_le_mul_left K (Nat.pow_le_pow_right a.positive (le_max_right d_w 1)))
  have hw3 : 1 ≤ a.X ^ max d_w 1 := Nat.one_le_pow _ _ a.positive
  dsimp [Main.Window.env]; linarith

/-! ## 2. Master `ABI.spec` transfer theorem (log-cost RAM → Word RAM) -/

theorem generic_wordram_transfer (P : SourceProgram)
    (cells L : Main.Input → ℕ)
    (C_c d_c D_L d_L C₀ k₀ : ℕ)
    (hcells : ∀ a : Main.Input, cells a ≤ C_c * 3 ^ a.n * a.X ^ d_c)
    (hx_lt : ∀ a : Main.Input, a.S < cells a)
    (hL : ∀ a : Main.Input, L a ≤ D_L * a.X ^ d_L)
    (hprefix : ∀ (a : Main.Input) (fuel : ℕ),
      SourceBounds P (Source.normalize P (Algorithm.init (Algorithm.loadBits (encodeBasis a.B))))
        fuel (cells a) (L a))
    (hhalt_wf : ∀ a : Main.Input,
      let steps := exponentialPolyBound C₀ k₀ a.n a.S
      ∀ s ∈ (Algorithm.execute P (encodeBasis a.B) steps).support,
        s.halted = true ∧ Algorithm.WellFormedBuffer s.mem) :
    let Q := ABI.program P
    Q.OracleFree ∧ ∃ C k c : ℕ, 1 ≤ C ∧ 1 ≤ c ∧
      ∀ a : Main.Input,
        let w := LinftySVP.Layered.WordRAMSpec.wordSize c a.n a.S
        let bound := exponentialPolyBound C k a.n a.S
        let steps := exponentialPolyBound C₀ k₀ a.n a.S
        (∀ t ∈ (exec w Q (encodeBasis a.B) bound).support,
          t.halted = true ∧ t.time ≤ bound ∧ t.peak ≤ bound) ∧
        (exec w Q (encodeBasis a.B) bound).map (fun t => readOutput t.mem) =
          (Algorithm.execute P (encodeBasis a.B) steps).map (fun s => Algorithm.readBits s.mem) := by
  intro Q
  refine ⟨ABI.program_oracleFree P, ?_⟩
  have hpow (m : ℕ) (a : Main.Input) : (L a + 1) ^ m ≤ (D_L + 1) ^ m * a.X ^ (m * d_L) := by
    have hL1 : L a + 1 ≤ (D_L + 1) * a.X ^ d_L := by
      have := Nat.one_le_pow d_L a.X a.positive; have := hL a; nlinarith
    calc (L a + 1) ^ m ≤ ((D_L + 1) * a.X ^ d_L) ^ m := Nat.pow_le_pow_left hL1 m
         _ = (D_L + 1) ^ m * a.X ^ (m * d_L) := by rw [mul_pow, ← pow_mul, mul_comm d_L m]
  let D_alloc := (arithmeticAllocationCoefficient + 3) * (D_L + 1) ^ 2
  let e_alloc := 2 * d_L
  have halloc (a : Main.Input) : allocationAllowance (L a) ≤ D_alloc * a.X ^ e_alloc :=
    (allocationAllowance_polynomial (L a)).trans (by have := hpow 2 a; dsimp [D_alloc, e_alloc]; nlinarith)
  let D_time := (1133 + arithmeticTimeCoefficient) * (D_L + 1) ^ 3
  let e_time := 3 * d_L
  have htime (a : Main.Input) : timeAllowance (L a) ≤ D_time * a.X ^ e_time :=
    (timeAllowance_polynomial (L a)).trans (by have := hpow 3 a; dsimp [D_time, e_time]; nlinarith)
  let E_fix := ar 751 + 3 * tableBase + 12 * C_c + 14
  let f_fix := d_c + 1
  let C_arena := E_fix + 3 * C₀ * D_alloc
  let d_arena := k₀ + e_alloc + f_fix
  have harena (a : Main.Input) :
      arenaCapacity (cells a) (3 + a.S.bits.length)
        (exponentialPolyBound C₀ k₀ a.n a.S) (L a) ≤ C_arena * 3 ^ a.n * a.X ^ d_arena := by
    have hs_bits : a.S.bits.length ≤ a.X :=
      (Compiler.Input.bitLength_le a.S).trans (by unfold Main.Input.X; omega)
    have hfixed : ar 751 + 1 + 3 * (tableBase + 4 * cells a + (3 + a.S.bits.length)) + 1 ≤
        E_fix * 3 ^ a.n * a.X ^ f_fix := by
      have hc1 : cells a ≤ C_c * 3 ^ a.n * a.X ^ f_fix := (hcells a).trans (pow_mul_le (by omega))
      have hx_pow : a.X ≤ 3 ^ a.n * a.X ^ f_fix :=
        (show a.X ≤ a.X ^ f_fix by simpa only [pow_one] using Nat.pow_le_pow_right a.positive (show 1 ≤ f_fix by omega)).trans
          (Nat.le_mul_of_pos_left _ (Nat.one_le_pow a.n 3 (by decide)))
      have h1_pow := one_le_expPoly a f_fix
      dsimp [E_fix]; nlinarith
    exact arenaCapacity_exponential _ _ _ _ a.n a.X C₀ D_alloc E_fix k₀ e_alloc f_fix
      a.positive hfixed le_rfl (halloc a)
  let K_P := (Compiler.program P).length + WordRAM.directLimit (Compiler.program P) + 2
  let M_req := C_arena + K_P + 1
  let c := max 5 (Nat.size M_req + d_arena + 5)
  let k := max 1 (max (k₀ + e_time) (max d_c (d_arena + 1)))
  let C := max 1 (98 + C₀ * D_time + (26 * C_c + 52) + c * C_arena)
  refine ⟨C, k, c, le_max_left _ _, (by decide : 1 ≤ 5).trans (le_max_left _ _), fun a => ?_⟩
  let w := LinftySVP.Layered.WordRAMSpec.wordSize c a.n a.S
  let bound := exponentialPolyBound C k a.n a.S
  let steps := exponentialPolyBound C₀ k₀ a.n a.S
  have hw5 : 5 ≤ w := (le_max_left 5 _).trans (Nat.le_mul_of_pos_right c (by omega))
  have hw_req : requiredWidth (Compiler.program P)
      (arenaCapacity (cells a) (3 + (encodeBasis a.B).length.bits.length) steps (L a)) ≤ w := by
    change requiredWidth (Compiler.program P) (arenaCapacity (cells a) (3 + a.S.bits.length) steps (L a)) ≤ w
    have hrw := arena_requiredWidth P (cells a) (3 + a.S.bits.length) steps (L a) M_req d_arena a.n a.S (by
      unfold exponentialPolyBound; have := harena a; have := one_le_expPoly a d_arena; dsimp [M_req, K_P]; nlinarith)
    have hsz := size_X_le_base a.n a.S
    have hc_hi : Nat.size M_req + d_arena + 5 ≤ c := le_max_right _ _
    have : 1 ≤ a.n + Nat.size a.S + 1 := by omega
    dsimp [w, LinftySVP.Layered.WordRAMSpec.wordSize]
    nlinarith [Nat.mul_le_mul_right (a.n + Nat.size a.S + 1) hc_hi]
  have habi := ABI.spec P (encodeBasis a.B) steps (cells a) (L a) w (hprefix a steps)
    (fun t ht => (hhalt_wf a t ht).1)
    (fun t ht => ⟨(hhalt_wf a t ht).2, wellFormed_header_lt_cells P (encodeBasis a.B) steps
      (cells a) (L a) (hprefix a steps) (hx_lt a) t ht (hhalt_wf a t ht).2⟩)
    (hx_lt a) hw5 hw_req
  let fuel_W := Compiler.Input.steps (encodeBasis a.B).length + steps * timeAllowance (L a) +
    ABI.outputAllowance (cells a)
  have h1_k := one_le_expPoly a k
  have hk_ge : 1 ≤ k ∧ k₀ + e_time ≤ k ∧ d_c ≤ k ∧ d_arena + 1 ≤ k := by dsimp [k]; omega
  have hC_ge : 98 + C₀ * D_time + (26 * C_c + 52) + c * C_arena ≤ C := le_max_right _ _
  have hfuel_le : fuel_W ≤ bound := by
    change Compiler.Input.steps a.S + (C₀ * 3 ^ a.n * a.X ^ k₀) * timeAllowance (L a) +
      ABI.outputAllowance (cells a) ≤ C * 3 ^ a.n * a.X ^ k
    have h1 : Compiler.Input.steps a.S ≤ 98 * 3 ^ a.n * a.X ^ k := by
      have hs := Compiler.Input.steps_linear a.S
      have hSX : a.S ≤ a.X := by unfold Main.Input.X; omega
      have hp : a.X ≤ a.X ^ k := by simpa only [pow_one] using Nat.pow_le_pow_right a.positive hk_ge.1
      have h3 : 1 ≤ 3 ^ a.n := Nat.one_le_pow a.n 3 (by decide)
      nlinarith
    have h2 : (C₀ * 3 ^ a.n * a.X ^ k₀) * timeAllowance (L a) ≤ (C₀ * D_time) * 3 ^ a.n * a.X ^ k := by
      calc _ ≤ (C₀ * 3 ^ a.n * a.X ^ k₀) * (D_time * a.X ^ e_time) := Nat.mul_le_mul_left _ (htime a)
           _ = (C₀ * D_time) * 3 ^ a.n * a.X ^ (k₀ + e_time) := by rw [pow_add]; ring
           _ ≤ _ := pow_mul_le hk_ge.2.1
    have h3_out : ABI.outputAllowance (cells a) ≤ (26 * C_c + 52) * 3 ^ a.n * a.X ^ k := by
      have := Compiler.Input.bitLength_le (cells a)
      have : ABI.outputAllowance (cells a) ≤ 26 * cells a + 52 := by dsimp [ABI.outputAllowance]; omega
      have := (hcells a).trans (pow_mul_le hk_ge.2.2.1)
      nlinarith
    have := Nat.mul_le_mul_right (a.X ^ k) (Nat.mul_le_mul_right (3 ^ a.n)
      (show 98 + C₀ * D_time + (26 * C_c + 52) ≤ C by omega))
    nlinarith
  have hpeak_le : w * arenaCapacity (cells a) (3 + (encodeBasis a.B).length.bits.length) steps (L a) ≤ bound := by
    change w * arenaCapacity (cells a) (3 + a.S.bits.length) steps (L a) ≤ C * 3 ^ a.n * a.X ^ k
    have hw_X : w ≤ c * a.X := by
      have := Nat.size_le.mpr a.S.lt_two_pow_self
      exact Nat.mul_le_mul_left c (by unfold Main.Input.X; omega)
    have hp : w * arenaCapacity (cells a) (3 + a.S.bits.length) steps (L a) ≤ (c * C_arena) * 3 ^ a.n * a.X ^ k := by
      calc _ ≤ (c * a.X) * (C_arena * 3 ^ a.n * a.X ^ d_arena) := Nat.mul_le_mul hw_X (harena a)
           _ = (c * C_arena) * 3 ^ a.n * a.X ^ (d_arena + 1) := by rw [pow_succ]; ring
           _ ≤ _ := pow_mul_le hk_ge.2.2.2
    exact hp.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  have hrun_eq : exec w Q (encodeBasis a.B) bound =
      FasterSVP.GDD26.WordRAM.run w Q fuel_W (FasterSVP.GDD26.WordRAM.init w (loadInput (encodeBasis a.B))) :=
    wordram_run_fuel_mono w Q _ hfuel_le (fun t ht => (habi.2 t ht).1)
  exact ⟨fun t ht => by
      rw [hrun_eq] at ht; obtain ⟨hh, htm, hpk⟩ := habi.2 t ht
      exact ⟨hh, htm.trans hfuel_le, hpk.trans hpeak_le⟩,
    by rw [hrun_eq]; exact habi.1⟩

/-! ## 3. Theorem 1.1 -/

section Theorem1_1
open LinftySVP.Layered.Main LinftySVP.Layered.Main.Assembly
open LinftySVP.Layered.Main.Impl LinftySVP.Layered.Main.Impl.ReduceBasis
open LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open SlideMemory SlideShort C5

private def mainObligationsWitness :
    { O : Main.Obligations // Main.program O = programOfC5 Impl.ReduceBasis.reduceBasis } :=
  obligations_of_final (finalParts finalShortPhases dynAccessAll)

private theorem wf_of_decodeOutput {n : ℕ} {m : Memory} {v : Vec n}
    (hd : Algorithm.decodeOutput n m = some v) : Algorithm.WellFormedBuffer m := by
  by_contra hnot; simp [Algorithm.decodeOutput, hnot] at hd

/-- Theorem 1.1 on the word RAM, and the compiled output law, for the compiled program
`ABI.program (programOfC5 reduceBasis)`. -/
theorem theorem_1_1_wordRAM_and_law :
    LinftySVP.Layered.WordRAMSpec.InfinitySVPSpec
      (ABI.program (programOfC5 Impl.ReduceBasis.reduceBasis)) ∧
    LinftySVP.Layered.WordRAMSpec.CompiledOutputLawSpec (programOfC5 Impl.ReduceBasis.reduceBasis)
      (ABI.program (programOfC5 Impl.ReduceBasis.reduceBasis)) := by
  obtain ⟨O, hprog⟩ := mainObligationsWitness
  obtain ⟨C_c, d_c, hcap⟩ := Main.cap_growth
  obtain ⟨D_w, d_w, hwid⟩ := Main.rootWidth_poly
  obtain ⟨D_L, d_L, hL⟩ := window_env_width_poly Main.rootWindow O.image.limit C_c d_c D_w d_w hcap hwid
  obtain ⟨C₀, k₀, hC₀, hamp⟩ := LinftySVP.Layered.Main.main_of_obligations O
  have htr := generic_wordram_transfer (Main.program O)
    (fun a => ((Main.rootWindow a).env O.image.limit).cells)
    (fun a => ((Main.rootWindow a).env O.image.limit).width)
    C_c d_c D_L d_L C₀ k₀ hcap
    (fun a => by change a.S < Main.cap a.n a.S; unfold Main.cap; omega) hL
    (fun a fuel => (Main.original_prefix O a fuel).2)
    (fun a s hs => by obtain ⟨hh, _, _, _, hd, _⟩ := (hamp a.n a.B a.valid).1 s hs; exact ⟨hh, wf_of_decodeOutput hd⟩)
  rw [hprog] at htr
  obtain ⟨hof, C, k, c, hC, hc, hrun⟩ := htr
  refine ⟨⟨hof, C, k, c, hC, hc, fun n B hB => ?_⟩, ⟨hof, C₀, k₀, C, k, c, hC₀, hC, hc, fun n B hB => ?_⟩⟩
  · obtain ⟨hres, hlaw⟩ := hrun ⟨n, B, hB⟩
    dsimp only [Main.Input.S] at hres hlaw
    obtain ⟨hsrc_exec, hsrc_prob⟩ := hamp n B hB
    rw [hprog] at hsrc_exec hsrc_prob
    refine ⟨fun t ht => ?_, ?_⟩
    · obtain ⟨hh_t, htime_t, hpeak_t⟩ := hres t ht
      obtain ⟨s, hs, hbits⟩ := (PMF.mem_support_map_iff _ _ _).mp
        (hlaw ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩)
      obtain ⟨_, _, _, v, hd, hlat, hv0⟩ := hsrc_exec s hs
      have hwf := wf_of_decodeOutput hd
      simp only [Algorithm.decodeOutput, hwf, ↓reduceIte] at hd
      exact ⟨hh_t, htime_t, hpeak_t, v, hbits ▸ hd, hlat, hv0⟩
    · rw [outputProb, toOuterMeasure_eq_map _ (fun u : FasterSVP.GDD26.WordRAM.State => readOutput u.mem) _ {out | ShortestVector B out}
          (fun t ht => by simp [(hres t ht).1]), hlaw,
        ← toOuterMeasure_eq_map _ (fun s : Algorithm.State => Algorithm.readBits s.mem)
          (fun s => s.halted = true ∧ Algorithm.GoodOutput B s.mem) {out | ShortestVector B out}
          (fun s hs => by
            obtain ⟨hhs, _, _, _, hd, _⟩ := hsrc_exec s hs
            simp [hhs, Algorithm.GoodOutput, Algorithm.decodeOutput, wf_of_decodeOutput hd, ShortestVector]),
        ← Algorithm.successProb_eq_execution]
      exact hsrc_prob
  · obtain ⟨hres, hlaw⟩ := hrun ⟨n, B, hB⟩
    have hsrc_exec := hprog ▸ (hamp n B hB).1
    exact ⟨fun s hs => by
        obtain ⟨hh, htime, hpeak, _, hd, _⟩ := hsrc_exec s hs
        exact ⟨hh, htime, hpeak, wf_of_decodeOutput hd⟩,
      fun t ht => by obtain ⟨h1, h2, h3⟩ := hres t ht; exact ⟨h1, h2, h3, trivial⟩, hlaw⟩

/-- **Theorem 1.1 on the randomized word RAM.** -/
theorem theorem_1_1_wordRAM :
    LinftySVP.Layered.WordRAMSpec.InfinitySVPSpec
      (ABI.program (programOfC5 Impl.ReduceBasis.reduceBasis)) :=
  theorem_1_1_wordRAM_and_law.1

/-- Compiling the program of Theorem 1.1 preserves its output law. -/
theorem theorem_1_1_compiled :
    LinftySVP.Layered.WordRAMSpec.CompiledOutputLawSpec (programOfC5 Impl.ReduceBasis.reduceBasis)
      (ABI.program (programOfC5 Impl.ReduceBasis.reduceBasis)) :=
  theorem_1_1_wordRAM_and_law.2

theorem theorem_1_1_wordRAM_exists : ∃ Q, LinftySVP.Layered.WordRAMSpec.InfinitySVPSpec Q :=
  ⟨_, theorem_1_1_wordRAM⟩

end Theorem1_1

/-! ## 4. Theorem 1.2 -/

section Theorem1_2
open LinftySVP.Layered.Enumeration

private theorem wf_of_decodeAll {n : ℕ} {m : Memory} {vs : List (Vec n)}
    (hd : decodeAllOutput n m = some vs) : Algorithm.WellFormedBuffer m := by
  by_contra hnot; simp [decodeAllOutput, hnot] at hd

private theorem enumeration_window_bounds (p : Prices) :
    (∃ C_c d_c : ℕ, ∀ a : Main.Input, (p.window a).hi ≤ C_c * 3 ^ a.n * a.X ^ d_c) ∧
    (∃ D_w d_w : ℕ, ∀ a : Main.Input, (p.window a).width ≤ D_w * a.X ^ d_w) := by
  obtain ⟨C_cap, d_cap, hcap⟩ := Main.cap_growth
  obtain ⟨D_std, d_std, hstd⟩ := Main.rootWidth_poly
  constructor
  · let C_s := p.slotPoly.coefficient + 3
    let d_s := p.slotPoly.degree
    have hslots (a : Main.Input) : p.slots a ≤ C_s * 3 ^ a.n * a.X ^ d_s := by
      have := one_le_expPoly a d_s; dsimp [Prices.slots, Polynomial.atInput, C_s, d_s]; nlinarith
    let K_coord := 2 * (p.coordinate.coefficient + 1) + 64
    let D_factor := 32 * K_coord
    let d_factor := p.coordinate.degree + 1
    have hfactor (a : Main.Input) :
        (a.n + 2) * (2 * p.coordinate.atInput a + 64) * 16 ≤ D_factor * a.X ^ d_factor := by
      have hn2 : a.n + 2 ≤ 2 * a.X := by unfold Main.Input.X; omega
      have hc : 2 * p.coordinate.atInput a + 64 ≤ K_coord * a.X ^ p.coordinate.degree := by
        have := Nat.one_le_pow p.coordinate.degree a.X a.positive; dsimp [Polynomial.atInput, K_coord]; nlinarith
      have := Nat.mul_le_mul hn2 hc
      dsimp [D_factor, d_factor]; rw [pow_succ]; nlinarith
    let d_hi := max d_cap (d_s + d_factor + 1)
    refine ⟨C_cap + (C_s + 1) * D_factor + 9 * C_s + 146, d_hi, fun a => ?_⟩
    have h1_hi := one_le_expPoly a d_hi
    have hcap_hi := (hcap a).trans (pow_mul_le (le_max_left d_cap (d_s + d_factor + 1)))
    have hslots1 : p.slots a + 1 ≤ (C_s + 1) * 3 ^ a.n * a.X ^ d_s := by
      have := hslots a; have := one_le_expPoly a d_s; nlinarith
    have hout_hi : p.outputRoom a ≤ ((C_s + 1) * D_factor) * 3 ^ a.n * a.X ^ d_hi := by
      calc p.outputRoom a ≤ ((C_s + 1) * 3 ^ a.n * a.X ^ d_s) * (D_factor * a.X ^ d_factor) :=
            Nat.mul_le_mul hslots1 (hfactor a)
        _ = ((C_s + 1) * D_factor) * 3 ^ a.n * a.X ^ (d_s + d_factor) := by rw [pow_add]; ring
        _ ≤ _ := pow_mul_le (by dsimp [d_hi]; omega)
    have hslots_n : p.slots a * a.n ≤ C_s * 3 ^ a.n * a.X ^ d_hi := by
      calc p.slots a * a.n ≤ (C_s * 3 ^ a.n * a.X ^ d_s) * a.X :=
            Nat.mul_le_mul (hslots a) (by unfold Main.Input.X; omega)
        _ = C_s * 3 ^ a.n * a.X ^ (d_s + 1) := by rw [pow_succ]; ring
        _ ≤ _ := pow_mul_le (by dsimp [d_hi]; omega)
    have hslots_hi := (hslots a).trans (pow_mul_le (k := d_hi) (by dsimp [d_hi]; omega))
    dsimp [Prices.window, Prices.vectors, Prices.indexB, Prices.indexA, Prices.logBase]
    nlinarith [show p.slots a * (3 * a.n) = 3 * (p.slots a * a.n) by ring,
      show p.slots a * (2 * a.n) = 2 * (p.slots a * a.n) by ring]
  · let d_w := max d_std (p.coordinate.degree + 1)
    refine ⟨D_std + (p.coordinate.coefficient + 3) + 8, d_w, fun a => ?_⟩
    have hw_std : Main.stdWidth a ≤ D_std * a.X ^ d_w :=
      (hstd a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right a.positive (le_max_left d_std (p.coordinate.degree + 1))))
    have hkw : p.keyWidth a ≤ (p.coordinate.coefficient + 3) * a.X ^ d_w := by
      have hc2 : p.coordinate.atInput a + 2 ≤ (p.coordinate.coefficient + 3) * a.X ^ p.coordinate.degree := by
        have := Nat.one_le_pow p.coordinate.degree a.X a.positive; dsimp [Polynomial.atInput]; nlinarith
      calc p.keyWidth a ≤ a.X * ((p.coordinate.coefficient + 3) * a.X ^ p.coordinate.degree) :=
            Nat.mul_le_mul (by unfold Main.Input.X; omega) hc2
        _ = (p.coordinate.coefficient + 3) * a.X ^ (p.coordinate.degree + 1) := by rw [pow_succ]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right a.positive (le_max_right _ _))
    have h8 := Nat.one_le_pow d_w a.X a.positive
    change Main.stdWidth a + p.keyWidth a + 8 ≤ _
    linarith

/-- Theorem 1.2 on the word RAM, and the compiled output law, for the compiled program
`ABI.program allShortestProgram`. -/
theorem allShortest_wordRAM_and_law :
    LinftySVP.Layered.WordRAMSpec.AllShortestSpec (ABI.program allShortestProgram) ∧
    LinftySVP.Layered.WordRAMSpec.CompiledOutputLawSpec allShortestProgram
      (ABI.program allShortestProgram) := by
  obtain ⟨C₁, k₁, hC₁, hconst⟩ := Enumeration.allShortest
  let O := finalExports.obligations
  let p := O.image.prices
  obtain ⟨⟨C_c, d_c, hhi⟩, ⟨D_w, d_w, hwid⟩⟩ := enumeration_window_bounds p
  obtain ⟨D_L, d_L, hL⟩ := window_env_width_poly p.window O.image.limit C_c d_c D_w d_w hhi hwid
  obtain ⟨hof, C, k, c, hC, hc, hrun⟩ := generic_wordram_transfer (Enumeration.program O)
    (fun a => ((p.window a).env O.image.limit).cells)
    (fun a => ((p.window a).env O.image.limit).width)
    C_c d_c D_L d_L C₁ k₁ hhi
    (fun a => by have := (Image.windowBounds p a).1; change Main.cap a.n a.S ≤ (p.window a).hi at this; unfold Main.cap at this; change a.S < (p.window a).hi; omega)
    hL (fun a fuel => (Enumeration.program_prefix O a fuel).2)
    (fun a s hs => by obtain ⟨hh, _, _, _, hd, _⟩ := (hconst a.n a.B a.valid).1 s hs; exact ⟨hh, wf_of_decodeAll hd⟩)
  refine ⟨⟨hof, C, k, c, hC, hc, fun n B hB => ?_⟩, ⟨hof, C₁, k₁, C, k, c, hC₁, hC, hc, fun n B hB => ?_⟩⟩
  · obtain ⟨hres, hlaw⟩ := hrun ⟨n, B, hB⟩
    dsimp only [Main.Input.S] at hres hlaw
    obtain ⟨hsrc_exec, hsrc_prob⟩ := hconst n B hB
    refine ⟨fun t ht => ?_, ?_⟩
    · obtain ⟨hh_t, htime_t, hpeak_t⟩ := hres t ht
      obtain ⟨s, hs, hbits⟩ := (PMF.mem_support_map_iff _ _ _).mp
        (hlaw ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩)
      obtain ⟨_, _, _, vs, hd, hnd, hne, hall⟩ := hsrc_exec s hs
      have hwf := wf_of_decodeAll hd
      simp only [decodeAllOutput, hwf, ↓reduceIte] at hd
      exact ⟨hh_t, htime_t, hpeak_t, vs, hbits ▸ hd, hnd, hne, hall⟩
    · have hlaw' : (exec (LinftySVP.Layered.WordRAMSpec.wordSize c n (inputSize B))
          (ABI.program allShortestProgram) (encodeBasis B) (exponentialPolyBound C k n (inputSize B))).map
          (fun t => readOutput t.mem) =
        (Algorithm.execute allShortestProgram (encodeBasis B)
          (exponentialPolyBound C₁ k₁ n (inputSize B))).map (fun s => Algorithm.readBits s.mem) := hlaw
      rw [outputProb, toOuterMeasure_eq_map _ (fun u : FasterSVP.GDD26.WordRAM.State => readOutput u.mem) _ {out | AllShortest B out}
          (fun t ht => by simp [(hres t ht).1]), hlaw',
        ← toOuterMeasure_eq_map _ (fun s : Algorithm.State => Algorithm.readBits s.mem)
          (fun s => s.halted = true ∧ GoodAllOutput B s.mem) {out | AllShortest B out}
          (fun s hs => by
            obtain ⟨hhs, _, _, _, hd, _⟩ := hsrc_exec s hs
            simp [hhs, GoodAllOutput, decodeAllOutput, wf_of_decodeAll hd, AllShortest]),
        ← allSuccessProb_eq_execution]
      exact hsrc_prob
  · obtain ⟨hres, hlaw⟩ := hrun ⟨n, B, hB⟩
    exact ⟨fun s hs => by
        obtain ⟨hh, htime, hpeak, _, hd, _⟩ := (hconst n B hB).1 s hs
        exact ⟨hh, htime, hpeak, wf_of_decodeAll hd⟩,
      fun t ht => by obtain ⟨h1, h2, h3⟩ := hres t ht; exact ⟨h1, h2, h3, trivial⟩, hlaw⟩

/-- **Theorem 1.2 on the randomized word RAM.** -/
theorem allShortest_wordRAM :
    LinftySVP.Layered.WordRAMSpec.AllShortestSpec (ABI.program allShortestProgram) :=
  allShortest_wordRAM_and_law.1

/-- Compiling the program of Theorem 1.2 preserves its output law. -/
theorem allShortest_compiled :
    LinftySVP.Layered.WordRAMSpec.CompiledOutputLawSpec allShortestProgram
      (ABI.program allShortestProgram) :=
  allShortest_wordRAM_and_law.2

theorem allShortest_wordRAM_exists : ∃ Q, LinftySVP.Layered.WordRAMSpec.AllShortestSpec Q :=
  ⟨_, allShortest_wordRAM⟩

end Theorem1_2

end LinftySVP.Layered.WordRAMFinal

#print axioms LinftySVP.Layered.WordRAMFinal.theorem_1_1_wordRAM
#print axioms LinftySVP.Layered.WordRAMFinal.theorem_1_1_compiled
#print axioms LinftySVP.Layered.WordRAMFinal.allShortest_wordRAM
#print axioms LinftySVP.Layered.WordRAMFinal.allShortest_compiled
