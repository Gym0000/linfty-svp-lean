import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInRelax
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInFrom
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumLoop

/-! Explicit-window (`FragW` / `RunsW`) execution of `Enum.settleParts`,
`Enum.neighbors`, `Enum.extract`, and `Enum.loop`, yielding `loopRunsIn_of_stride`
and the unconditional fixed-stride `loopRunsIn₂ : LoopRunsIn₂`. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open UniformPrepared (FragmentIn)
open private C5.pop_spec C5.PopSpec C5.slot C5.parity_bound from LinftySVP.Layered.Proofs.C5.Voronoi
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

/-! ### Prefix invariants for `Enum.neighbors` -/

private theorem foldlM_snoc {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (lo : ℚ)
    (xs : List (Coeff d)) (v : Coeff d) : ∀ (A : Table d),
    let r0 := xs.foldlM (C5.relax B t z lo) A
    let r1 := (xs ++ [v]).foldlM (C5.relax B t z lo) A
    r1.out = (C5.relax B t z lo r0.out v).out ∧
    r1.localOps = r0.localOps + (C5.relax B t z lo r0.out v).localOps ∧
    r1.peak = max r0.peak (C5.relax B t z lo r0.out v).peak := by
  induction xs with
  | nil =>
    intro A
    simp [List.nil_append, List.foldlM_nil, List.foldlM_cons, Pure.pure, C5.paid,
      bind_out, bind_localOps, bind_peak]
  | cons x xs ih =>
    intro A
    simp only [List.cons_append, List.foldlM_cons, bind_out, bind_localOps, bind_peak]
    obtain ⟨ho, hl, hp⟩ := ih (C5.relax B t z lo A x).out
    exact ⟨ho, by omega, by omega⟩

private theorem neighborsPrefix_eq {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d))
    (z : Coeff d) (lo : ℚ) (A : Table d) (ops pk : ℕ) :
    ∀ k ≤ V.length,
      let r0 := (V.take k).foldlM (C5.relax B t z lo) A
      (Enum.neighborsPrefix B t V z lo A ops pk k).out = r0.out ∧
      (Enum.neighborsPrefix B t V z lo A ops pk k).localOps = ops + r0.localOps ∧
      (Enum.neighborsPrefix B t V z lo A ops pk k).peak = max pk r0.peak := by
  intro k hk
  induction k with
  | zero =>
    simp [Enum.neighborsPrefix, List.take_zero, Pure.pure, C5.paid]
  | succ k ih =>
    obtain ⟨ho, hl, hp⟩ := ih (by omega)
    have sn := foldlM_snoc B t z lo (V.take k) V[k] A
    rw [← List.take_succ_eq_append_getElem hk] at sn
    rw [Enum.neighbors_next B t V z lo A ops pk ⟨k, hk⟩]
    simp only [bind_out, bind_localOps, bind_peak, Fin.getElem_fin, ho, hl, hp]
    exact ⟨sn.1.symm, by omega, by omega⟩

private theorem take_foldlM_mono {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d))
    (z : Coeff d) (lo : ℚ) (A : Table d) :
    ∀ k ≤ V.length,
      let r0 := (V.take k).foldlM (C5.relax B t z lo) A
      let r := V.foldlM (C5.relax B t z lo) A
      r0.localOps ≤ r.localOps ∧ r0.peak ≤ r.peak ∧ r0.out.size = A.size := by
  have step : ∀ k < V.length,
      let r0 := (V.take k).foldlM (C5.relax B t z lo) A
      let r1 := (V.take (k + 1)).foldlM (C5.relax B t z lo) A
      r0.localOps ≤ r1.localOps ∧ r0.peak ≤ r1.peak ∧ r1.out.size = r0.out.size := by
    intro k hk
    have sn := foldlM_snoc B t z lo (V.take k) V[k] A
    rw [← List.take_succ_eq_append_getElem hk] at sn
    dsimp only
    exact ⟨by omega, by omega, sn.1 ▸ Enum.relax_size ..⟩
  intro k hk
  have sz : ((V.take k).foldlM (C5.relax B t z lo) A).out.size = A.size := by
    induction k with
    | zero => simp [List.take_zero, Pure.pure, C5.paid]
    | succ k ih => rw [(step k hk).2.2, ih (by omega)]
  have reach : ∀ rem k, V.length = k + rem →
      ((V.take k).foldlM (C5.relax B t z lo) A).localOps ≤ (V.foldlM (C5.relax B t z lo) A).localOps ∧
      ((V.take k).foldlM (C5.relax B t z lo) A).peak ≤ (V.foldlM (C5.relax B t z lo) A).peak := by
    intro rem
    induction rem with
    | zero =>
      intro k hk'
      subst (by omega); rw [List.take_length]; exact ⟨le_rfl, le_rfl⟩
    | succ rem ih =>
      intro k hk'
      have s := step k (by omega)
      have t := ih (k + 1) (by omega)
      exact ⟨s.1.trans t.1, s.2.1.trans t.2⟩
  obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hk
  have hr := reach rem k hrem
  exact ⟨hr.1, hr.2, sz⟩

private theorem neighborsPrefix_tableW {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d))
    (z : Coeff d) (lo : ℚ) (A : Table d) (ops pk E : ℕ)
    (tw : TableW A E) (pkE : (V.foldlM (C5.relax B t z lo) A).peak ≤ E) :
    ∀ k ≤ V.length, TableW (Enum.neighborsPrefix B t V z lo A ops pk k).out E := by
  intro k hk
  rw [(neighborsPrefix_eq B t V z lo A ops pk k hk).1]
  have h1 := relaxes_tableW B t z lo (V.take k) A E tw
  exact h1.mono (max_le le_rfl ((take_foldlM_mono B t V z lo A k hk).2.1.trans pkE))

/-! ### `Enum.settleParts`, `Enum.neighbors`, and `Enum.extract` -/

theorem settleW {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp dp tb n : ℕ)
    (A : Table d) (capA : A.size = n) (i : Fin A.size) (q : ℚ) (z : Coeff d) (T X : ℕ)
    (cap : 257 ≤ T) (tableT : tb + n * (d + 1) ≤ T) (addrW : T.size ≤ X)
    (vals : ∀ j, bits (z j) ≤ X) (qW : Rational.Width q X) :
    let k := Slots.atIndex tb d i.val
    FragW (seqs Enum.settleParts) (Enum.settleWrites d zp k)
      (UniformVEnum.MarkInput B t V p s tp vp zp dp tb n A i q z)
      (fun e => Slots.At (A.setIfInBounds i.val (some (z, false))) tb e ∧ CoeffAt e zp z ∧
        e Relax.u.val = (zp : ℤ) ∧ Rational.Pair e 182 q) T X := by
  intro k
  by_cases room : 257 < zp ∧ zp + d ≤ dp ∧ dp + d ≤ tb
  swap; · exact FragW.vacuous (fun _ h => room ⟨h.frame.layout.above, h.frame.layout.residual, h.frame.ordered⟩)
  have hi := room.1
  obtain ⟨low, kT, _⟩ := slotIndex_bounds i (capA ▸ tableT)
  have kh : 257 < k := by omega
  let D := Enum.settleWrites d zp k
  let P0 := UniformVEnum.MarkInput B t V p s tp vp zp dp tb n A i q z
  let P1 (b : Memory) := b Pop.winner.val = ((k + 1 : ℕ) : ℤ) ∧ b current.val = (zp : ℤ) ∧
    Rational.Pair b 144 q ∧ Literals b
  have s1 : FragW (copyZ current Pop.winner) D P0 P1 T X := by
    have sub : vecTemps ∪ words zp d ⊆ D :=
      Finset.union_subset_union (by decide : vecTemps ⊆ Enum.settleRegs) Finset.subset_union_left
    apply ((FragW.ofIn (UniformPrepared.copyIn current Pop.winner zp (k + 1) T X z hi (by decide) (by decide)
      (Or.inr (Or.inr (by omega))) (Or.inr kT) (by omega) addrW vals) le_rfl le_rfl).weaken (P' := P0)
      (fun a h => by
        obtain ⟨l, e, ptr, v⟩ := Enum.locate h.located h.selected
        exact ⟨h.frame.currentPtr, by simpa only [k, e] using ptr, h.frame.input.matrix.columns,
          h.frame.input.literals, by simpa only [k, e] using v⟩) (fun _ _ => trivial)).retain sub
    intro a b h ab _
    obtain ⟨l, e, ptr, _⟩ := Enum.locate h.located h.selected
    have rg (r : R) (rh : 120 ≤ r.val) := outside_cursor hi ab r rh
    exact ⟨(rg Pop.winner (by decide)).trans (by simpa only [k, e] using ptr),
      (rg current (by decide)).trans h.frame.currentPtr,
      ⟨(rg 144 (by decide)).trans h.selected.2.1.num, (rg 145 (by decide)).trans h.selected.2.1.den⟩,
      vector_literals hi ab h.frame.input.literals⟩
  have s2 : RunsW (Layered.block Enum.settleOps) P1 T X := by
    apply RunsW.block
    intro w hT hX b h
    have hi' := cap.trans hT
    have wp : b 146 = ((k + 1 : ℕ) : ℤ) := h.1
    have cp : b 169 = (zp : ℤ) := h.2.1
    have qn : b 144 = q.num := h.2.2.1.num
    have qd : b 145 = (q.den : ℤ) := h.2.2.1.den
    have z0 : b 44 = 0 := h.2.2.2.1
    have o1 : b 45 = 1 := h.2.2.2.2.1
    have fetch : (((k + 1 : ℕ) : ℤ) - 1).toNat = k := by omega
    have rda {u : ℕ} (hu : u ≤ T) : addressBits u ≤ (w.env 0).width := word_le addrW hX hu
    have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
    have wn : bits q.num ≤ (w.env 0).width := qW.num.trans hX
    have wd : addressBits q.den ≤ (w.env 0).width := qW.den.trans hX
    simp [Enum.settleOps, qmov, mov, zero, MV.one, addr, Pop.winner, Pop.score, Relax.u, Relax.lo, current,
      safeBlock, safeOp, Named.Op.lower, bank, Op.eval, Op.instruction, memoryAddresses, operands,
      Finsupp.update_apply, wp, cp, qn, qd, z0, o1, fetch, w0, wn, wd,
      show k ≠ 169 by omega, show k ≠ 44 by omega, show k ≠ 144 by omega, show k ≠ 145 by omega,
      show (169 : ℕ) ≠ k by omega, show (44 : ℕ) ≠ k by omega, show (144 : ℕ) ≠ k by omega, show (145 : ℕ) ≠ k by omega]
    all_goals repeat' apply And.intro
    all_goals first | omega | exact rda (by omega)
  exact (RunsW.after s1 s2.thenSkip).withFragment
    (UniformVEnum.settleU B t V p s tp vp zp dp tb n A capA i q z)

/-! ### `Enum.loop`, `loopRunsIn_of_stride`, and `loopRunsIn₂` -/

private theorem foundIndex' {m d} (B : Mat m d) (t : Point m) (A : Table d) {i q z}
    (event : (C5.popIndex B t A).out = some (i, q, z)) : i < A.size := by
  have spec := C5.pop_spec B t A
  rw [event] at spec
  have hit : A[i]?.join = some (z, true) := spec.1
  by_contra no
  simp [Array.getElem?_eq_none (by omega : A.size ≤ i)] at hit

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
