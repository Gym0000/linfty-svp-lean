import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumLinearWalk
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInFrom
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumCVP

/-! CVP.body under the same stride and layout premises as the caller. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open UniformPrepared (FragmentIn)
open private UniformVEnum.tick UniformVEnum.tickU from LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumCVP
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

theorem sweepW₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp xp : ℕ)
    (n scale : ℕ) (z : Coeff d) (ops pk T X E : ℕ)
    (lay : Walk.Arrangement B V p s tp vp zp xp)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T) (xpT : xp + 2 * m ≤ T)
    (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (wb : width B ≤ E) (wt : pwidth t ≤ E) (wv : ∀ v ∈ V, zwidth v ≤ E)
    (pkE : (Dyadic.descend B V t n scale z).peak ≤ E)
    (polyX : arithmeticWords₂ m d E ≤ X) (nW : n.size ≤ X)
    (opsW : (ops + (Dyadic.descend B V t n scale z).localOps).size ≤ X)
    (pkW : (max pk (Dyadic.descend B V t n scale z).peak).size ≤ X) :
    let r := Dyadic.descend B V t n scale z
    FragW CVP.sweep (CVP.sweepWrites m d zp xp)
      (UniformVEnum.SweepInput B t V p s tp vp zp xp ⟨⟨n, z, ops, pk⟩, scale⟩)
      (fun v => CoeffAt v zp r.out ∧ MV.Ledger v (ops + r.localOps) (max pk r.peak) ∧ Face.Input B t V p s tp vp v) T X := by
  let D := CVP.sweepWrites m d zp xp
  have ctlD : ctl ∈ D := Finset.mem_union_left _ (by decide : ctl ∈ CVP.sweepRegs)
  have bodyD : Walk.bodyWrites m d zp xp ⊆ D := Finset.union_subset_union Finset.subset_union_left (by rfl)
  have tickD : ({174, 178} : Finset ℕ) ⊆ D :=
    (by decide : ({174, 178} : Finset ℕ) ⊆ CVP.sweepRegs).trans Finset.subset_union_left
  have h4 := small_le_arithmeticWords₂ m d E
  have hd : d ≤ E := (d_le_width B).trans wb
  have fuelW : (2 ^ d).size ≤ X := by
    rw [Nat.size_pow]
    omega
  have runLoop : ∀ n scale z ops pk,
      (Dyadic.descend B V t n scale z).peak ≤ E →
      n.size ≤ X →
      (ops + (Dyadic.descend B V t n scale z).localOps).size ≤ X →
      (max pk (Dyadic.descend B V t n scale z).peak).size ≤ X →
      FragW CVP.sweep D (UniformVEnum.SweepInput B t V p s tp vp zp xp ⟨⟨n, z, ops, pk⟩, scale⟩) (fun _ => True) T X := by
    intro n
    induction n with
    | zero =>
      intro scale z ops pk _ _ _ _
      exact FragW.done (x := 0) cap (Nat.zero_le X) (by decide : ¬0 < (0 : ℤ)) (fun _ h => h.2) ctlD (fun _ _ => trivial)
    | succ k ih =>
      intro scale z ops pk pkE' nW' opsW' pkW'
      let wRun := C5.walk B V t scale (2 ^ d) z
      have ds := descend_succ_facts B V t k scale z
      obtain ⟨wPkE, rPkE⟩ := max_le_iff.mp (ds.2 ▸ pkE')
      have wOpsW : (ops + wRun.localOps).size ≤ X :=
        (Nat.size_le_size (by dsimp only [wRun]; omega)).trans opsW'
      have wPkW : (max pk wRun.peak).size ≤ X :=
        (Nat.size_le_size (by rw [ds.2]; dsimp only [wRun]; omega)).trans pkW'
      have scE : scale.size ≤ E := by
        obtain ⟨j, hj⟩ : ∃ j, 2 ^ d = j + 1 := ⟨2 ^ d - 1, by have := Nat.one_le_two_pow (n := d); omega⟩
        have h := (walk_succ_facts B V t scale j z).2.2.1
        rw [← hj] at h
        have h' : Walk.stepWidth B t V scale z ≤ E := h.trans wPkE
        unfold Walk.stepWidth Walk.arg at h'
        omega
      let l0 : UniformVEnum.Level d := ⟨⟨k + 1, z, ops, pk⟩, scale⟩
      let l1 : UniformVEnum.Level d := ⟨⟨k, wRun.out, ops + wRun.localOps, max pk wRun.peak⟩, scale / 2⟩
      let Mid (b : Memory) := CoeffAt b zp wRun.out ∧ MV.Ledger b (ops + wRun.localOps) (max pk wRun.peak) ∧
        Face.Input B t V p s tp vp b ∧ b CVP.levels.val = ((k + 1 : ℕ) : ℤ) ∧
        b Walk.scale.val = (scale : ℤ) ∧ b Walk.fuel.val = ((2 ^ d : ℕ) : ℤ) ∧
        b current.val = (zp : ℤ) ∧ b MV.residual.val = (xp : ℤ)
      have s1 : FragW Walk.body D (UniformVEnum.SweepInput B t V p s tp vp zp xp l0) Mid T X := by
        apply ((walkW₂ B t V p s tp vp zp xp scale (2 ^ d) z ops pk T X E lay cap mT dT xpT addrW sW
          wb wt wv wPkE polyX fuelW wOpsW wPkW).weaken (P' := UniformVEnum.SweepInput B t V p s tp vp zp xp l0)
          (fun _ h => h.1) (fun _ => id)).retain bodyD
        intro a b h ab out
        have reg (q : R) (free : q.val ∉ Walk.bodyRegs) := Walk.body_reg lay.above lay.residual ab q free
        exact ⟨out.1, out.2.1, out.2.2, (reg CVP.levels (by decide)).trans h.2,
          (reg Walk.scale (by decide)).trans h.1.scaleVal, (reg Walk.fuel (by decide)).trans h.1.fuelVal,
          (reg current (by decide)).trans h.1.currentPtr, (reg MV.residual (by decide)).trans h.1.residualPtr⟩
      let tickOps : Ops := UniformVEnum.tick
      have tickRun : RunsW (Layered.block tickOps)
          (fun b => b 178 = ((k + 1 : ℕ) : ℤ) ∧ b 174 = (scale : ℤ) ∧ b 45 = 1 ∧ b 46 = 2) T X := by
        apply RunsW.block
        intro w hT hX b h
        have wsc : addressBits scale ≤ (w.env 0).width := (scE.trans (by omega)).trans hX
        have w1 : bits (1 : ℤ) ≤ (w.env 0).width := (show 1 ≤ X by omega).trans hX
        have w2 : bits (2 : ℤ) ≤ (w.env 0).width := (show 2 ≤ X by omega).trans hX
        have wk : bits ((k : ℤ) + 1) ≤ (w.env 0).width := by
          simpa only [Nat.cast_add, Nat.cast_one] using
            (show bits ((k + 1 : ℕ) : ℤ) ≤ (w.env 0).width from nW'.trans hX)
        simp [tickOps, UniformVEnum.tick, dec, MV.one, MV.two, Walk.scale, CVP.levels, safeBlock, safeOp,
          Named.Op.lower, bank, Op.eval, Op.instruction, memoryAddresses, operands, Finsupp.update_apply,
          h.1, h.2.1, h.2.2.1, h.2.2.2, wsc, w1, w2, wk]
        all_goals omega
      have s2 : FragW (Layered.block tickOps) D Mid (UniformVEnum.SweepInput B t V p s tp vp zp xp l1) T X := by
        apply ((tickRun.withFragment (UniformVEnum.tickU (k + 1) scale)).weaken (P' := Mid)
          (fun _ h => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.1.literals.2.1, h.2.2.1.literals.2.2⟩)
          (fun _ => id)).retain tickD
        intro _ c h bc out
        have left : c 178 = (k : ℤ) := by rw [out.1]; push_cast; omega
        exact ⟨⟨CVP.keep_input h.2.2.1 bc (by decide) (by decide),
          (bc _ (by decide)).trans h.2.2.2.2.2.2.1, (bc _ (by decide)).trans h.2.2.2.2.2.2.2, out.2,
          (bc _ (by decide)).trans h.2.2.2.2.2.1, h.1.bank bc (by decide), h.2.1.keep bc (by decide) (by decide)⟩, left⟩
      have step : FragW (seqs [Walk.body, Layered.block tickOps]) D
          (UniformVEnum.SweepInput B t V p s tp vp zp xp l0)
          (UniformVEnum.SweepInput B t V p s tp vp zp xp l1) T X :=
        s1.seq (s2.seq (FragW.skip D _ T X))
      have tail := ih (scale / 2) wRun.out (ops + wRun.localOps) (max pk wRun.peak) rPkE
        ((Nat.size_le_size (by omega : k ≤ k + 1)).trans nW')
        (by simpa [wRun, Nat.add_assoc, ← ds.1] using opsW')
        (by simpa [wRun, max_assoc, ← ds.2] using pkW')
      exact FragW.more (x := ((k + 1 : ℕ) : ℤ)) cap nW' (by positivity) (fun _ h => h.2) ctlD (fun _ h => UniformVEnum.SweepInput.reset h) step tail
  exact (runLoop n scale z ops pk pkE nW opsW pkW).withFragment
    (UniformVEnum.sweepU B t V p s tp vp zp xp lay ⟨⟨n, z, ops, pk⟩, scale⟩)

/-! ### `CVP.body` and `CVPRunsIn` instantiations -/

theorem cvpRuns₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d))
    (p s tp vp zp ops pk T X : ℕ) (lay : Walk.Arrangement B V p s tp vp zp (zp + d))
    (topT : Enum.past zp m d ≤ T) (wide : enumWords₂ B t V ops pk + T.size + 2 ≤ X)
    (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X) :
    RunsW CVP.body (UniformVEnum.CVPInput B t V p s tp vp zp (zp + d) ops pk) T X := by
  let E := enumBase B t V
  let f := C5.face B t V
  let k := CVP.height B V t
  let D := CVP.writes m d zp (zp + d)
  obtain ⟨ep, _⟩ := past_facts zp m d
  have hz := lay.above
  have cap : 257 ≤ T := by omega
  have addrW : T.size ≤ X := by omega
  have mT : m ≤ T := by omega
  have dT : d ≤ T := by omega
  have xpT : zp + d + 2 * m ≤ T := by omega
  have wb : width B ≤ E := width_le_base B t V
  have wt : pwidth t ≤ E := pwidth_le_base B t V
  have wv : ∀ v ∈ V, zwidth v ≤ E := fun v hv => (le_coeffWords hv).trans (coeffWords_le_base B t V)
  have hd : d ≤ E := (d_le_width B).trans wb
  have pb := enumArithmetic_bounds (m := m) (d := d) (E := E) le_rfl
  have h4 := small_le_arithmeticWords₂ m d E
  have polyX : arithmeticWords₂ m d E ≤ X := by unfold enumWords₂ at wide; dsimp [E]; omega
  have ce := cvp_le_enumerate B V t
  have cs := cvp_split B V t
  have allOpsW : (ops + (C5.cvp B V t).localOps).size ≤ X :=
    ((Nat.size_le_size (Nat.add_le_add_left ce.1 ops)).trans (ledger_le_enumWords₂ B t V ops pk)).trans (by omega)
  have allPkW : (max pk (C5.cvp B V t).peak).size ≤ X :=
    ((Nat.size_le_size (max_le_max_left pk ce.2)).trans (peakLedger_le_enumWords₂ B t V ops pk)).trans (by omega)
  have fOpsW : (ops + f.localOps).size ≤ X :=
    (Nat.size_le_size (by dsimp only [f]; omega)).trans allOpsW
  have fPkW : (max pk f.peak).size ≤ X :=
    (Nat.size_le_size (by rw [cs.2]; dsimp only [f]; omega)).trans allPkW
  have cwW : ∀ v ∈ V, UniformPrepared.coeffWords v ≤ X := fun v hv =>
    (enumArithmetic_bounds (m := m) (d := d) (E := E) (wv v hv)).2.2.2.2.trans polyX
  have push {W : Finset ℕ} (sub : W ⊆ CVP.regs) : W ⊆ D := sub.trans Finset.subset_union_left
  let P0 := UniformVEnum.CVPInput B t V p s tp vp zp (zp + d) ops pk
  let P1 (b : Memory) := Face.Input B t V p s tp vp b ∧ b current.val = (zp : ℤ) ∧
    b MV.residual.val = ((zp + d : ℕ) : ℤ) ∧ Face.Selected f.out b ∧
    MV.Ledger b (ops + f.localOps) (max pk f.peak)
  let P2 (c : Memory) := Face.Input B t V p s tp vp c ∧ c current.val = (zp : ℤ) ∧
    c MV.residual.val = ((zp + d : ℕ) : ℤ) ∧ Rational.Pair c 132 f.out.1 ∧
    CoeffAt c zp (0 : Coeff d) ∧ MV.Ledger c (ops + f.localOps) (max pk f.peak)
  let l0 : UniformVEnum.Level d := ⟨⟨k + 1, 0, ops + f.localOps, max pk f.peak⟩, 2 ^ k⟩
  have s1 : FragW Face.body D P0 P1 T X := by
    apply ((faceW B t V p s tp vp ops pk T X E cap mT dT
      (fun row col => by have := lay.basis row col; omega) (Or.inr (by have := lay.point; omega))
      (by have := lay.facets; omega) addrW sW wb wt wv (pb.2.1.trans polyX) (pb.2.2.1.trans polyX)
      (pb.1.trans polyX) cwW (by omega) fOpsW fPkW).weaken (P' := P0) (fun _ h => ⟨h.1, h.2.2.2⟩)
      (fun _ => id)).retain (push (by decide))
    intro a b h ab sel
    exact ⟨h.1.keep ab, (ab _ (by decide)).trans h.2.1, (ab _ (by decide)).trans h.2.2.1, sel.1, sel.2.1⟩
  have s2 : FragW (fillZero current) D P1 P2 T X := by
    have mid : vecTemps ∪ words zp d ⊆ D := Finset.union_subset_union (by decide) Finset.subset_union_left
    apply ((fillZeroW current zp d T X hz (by decide) cap (by omega) addrW).weaken (P' := P1)
      (fun _ h => ⟨h.2.1, h.1.matrix.columns, h.1.literals⟩) (fun _ => id)).retain mid
    intro b c h bc zero
    have reg (r : R) (rh : 120 ≤ r.val) := outside_cursor hz bc r rh
    exact ⟨CVP.clear_input h.1 lay bc, (reg current (by decide)).trans h.2.1,
      (reg MV.residual (by decide)).trans h.2.2.1,
      ⟨(reg 132 (by decide)).trans h.2.2.2.1.ratioVal.num, (reg 133 (by decide)).trans h.2.2.2.1.ratioVal.den⟩,
      zero, ⟨(reg ledger (by decide)).trans h.2.2.2.2.1, (reg peak (by decide)).trans h.2.2.2.2.2⟩⟩
  have qw : Rational.Width f.out.1 (ratioValW m d E) := face_out_width B t V wb wt wv
  have hkE : k + 1 ≤ E := (cvp_height_le_peak B V t).trans (cvp_peak_le_base B t V)
  have s3 : FragW (seqs CVP.scaleParts) D P2 (UniformVEnum.SweepInput B t V p s tp vp zp (zp + d) l0) T X := by
    have wX : max 2 (ratioValW m d E) ≤ X := max_le (by omega) (by have := pb.1; omega)
    have kW : (⌈f.out.1⌉₊).size + 1 ≤ X := hkE.trans (by omega)
    have dW : d + 1 ≤ X := by omega
    apply ((scaleW f.out.1 (Face.nonneg B t V) d T X (ratioValW m d E) cap qw wX kW dW).weaken (P' := P2)
      (fun _ h => ⟨h.2.2.2.1, h.1.matrix.columns, h.1.literals⟩) (fun _ => id)).retain (push (by decide))
    intro c e h ce sc
    exact ⟨⟨CVP.keep_input h.1 ce (by decide) (by decide), (ce _ (by decide)).trans h.2.1,
      (ce _ (by decide)).trans h.2.2.1, sc.2.1, sc.2.2, h.2.2.2.2.1.bank ce (by decide),
      h.2.2.2.2.2.keep ce (by decide) (by decide)⟩, sc.1⟩
  have s4 : FragW CVP.sweep D (UniformVEnum.SweepInput B t V p s tp vp zp (zp + d) l0) (fun _ => True) T X := by
    have tail : CVP.sweepWrites m d zp (zp + d) ⊆ D :=
      Finset.union_subset_union (by decide : CVP.sweepRegs ⊆ CVP.regs) (by rfl)
    have tPkE : (CVP.tailResult B V t).peak ≤ E :=
      (le_max_right f.peak _).trans (cs.2 ▸ cvp_peak_le_base B t V)
    have nW : (k + 1).size ≤ X :=
      ((size_le_self _).trans hkE).trans (by omega)
    have tOpsW : (ops + f.localOps + (CVP.tailResult B V t).localOps).size ≤ X := by
      simpa [f, Nat.add_assoc, ← cs.1] using allOpsW
    have tPkW : (max (max pk f.peak) (CVP.tailResult B V t).peak).size ≤ X := by
      simpa [f, max_assoc, ← cs.2] using allPkW
    exact (sweepW₂ B t V p s tp vp zp (zp + d) (k + 1) (2 ^ k) 0 (ops + f.localOps) (max pk f.peak) T X E
      lay cap mT dT xpT addrW sW wb wt wv tPkE polyX nW tOpsW tPkW).retain tail (fun _ _ _ _ _ => trivial)
  have tail : FragW (seqs (CVP.scaleParts ++ [CVP.sweep])) D P2 (fun _ => True) T X :=
    FragW.append (xs := CVP.scaleParts) (ys := [CVP.sweep]) s3 (s4.seq (FragW.skip D _ T X))
  exact (s1.seq (s2.seq tail)).runs

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
