import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumLinearRelax
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInLoop

/-! Pending slot extraction and its full neighbor scan. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open UniformPrepared (FragmentIn)
open private UniformVEnumIn.neighborsPrefix_eq UniformVEnumIn.take_foldlM_mono UniformVEnumIn.neighborsPrefix_tableW from LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInLoop
open private C5.pop_spec C5.PopSpec C5.slot C5.parity_bound from LinftySVP.Layered.Proofs.C5.Voronoi
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

theorem neighborsW₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp dp tb n : ℕ)
    (z : Coeff d) (q : ℚ) (A : Table d) (capA : A.size = n) (ops pk T X E F : ℕ)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T) (powT : 2 ^ d ≤ T) (tableT : tb + n * (d + 1) ≤ T)
    (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X) (lenW : V.length.size ≤ X)
    (wb : width B ≤ E) (wt : pwidth t ≤ E) (wz : zwidth z ≤ E) (wv : ∀ v ∈ V, zwidth v ≤ E)
    (tw : TableW A E) (qW : Rational.Width q (scoreOperandLimit m d (2 * E)))
    (pkE : (V.foldlM (C5.relax B t z q) A).peak ≤ E)
    (polyX : arithmeticWords₂ m d E + T.size ≤ X)
    (tot : ops + (V.foldlM (C5.relax B t z q) A).localOps ≤ F) (FX : F.size ≤ X)
    (pkW : (max pk (V.foldlM (C5.relax B t z q) A).peak).size ≤ X) :
    let r := V.foldlM (C5.relax B t z q) A
    FragW Enum.neighbors (Enum.neighborWrites d n dp tb)
      (fun a => UniformVEnum.NeighborInput B t V p s tp vp zp dp tb n z q a ∧ Slots.At A tb a ∧ MV.Ledger a ops pk)
      (fun b => Slots.At r.out tb b ∧ r.out.size = n ∧ MV.Ledger b (ops + r.localOps) (max pk r.peak)) T X := by
  intro r
  by_cases lay : Walk.Arrangement B V p s tp vp zp dp
  swap; · exact FragW.vacuous (fun _ h => lay h.1.frame.layout)
  by_cases order : 257 < zp ∧ zp + d ≤ dp ∧ dp + d ≤ tb
  swap; · exact FragW.vacuous (fun _ h => order ⟨h.1.frame.layout.above, h.1.frame.layout.residual, h.1.frame.ordered⟩)
  let S := Enum.neighborsPrefix B t V z q A ops pk
  let K := UniformVEnum.NeighborInput B t V p s tp vp zp dp tb n z q
  let FW := Enum.probeWrites d n dp tb
  let W := Enum.neighborWrites d n dp tb
  let I (k : ℕ) (a : Memory) := K a ∧ Slots.At (S k).out tb a ∧ (S k).out.size = n ∧ MV.Ledger a (S k).localOps (S k).peak
  let os : Ops := [.mul Relax.v 200 rank, .add Relax.v facets Relax.v]
  let row := seqs [Layered.block os, Relax.body]
  have hd : d ≤ E := (d_le_width B).trans wb
  have oneX : 1 ≤ X := (Nat.size_le_size (by omega : 1 ≤ T)).trans addrW
  have toF : ({184} : Finset ℕ) ⊆ FW := (by decide : ({184} : Finset ℕ) ⊆ Enum.probeRegs).trans Finset.subset_union_left
  have each (i : Fin V.length) : FragW row FW
      (fun a => I i.val a ∧ a 200 = (i.val : ℤ) ∧ a 201 = ((V.length - i.val : ℕ) : ℤ) ∧ a 45 = 1)
      (I (i.val + 1)) T X := by
    have span : i.val * d + d ≤ V.length * d := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d i.isLt
    have fac := lay.facets
    let a₀ := (S i.val).out
    have eq0 := UniformVEnumIn.neighborsPrefix_eq B t V z q A ops pk i.val i.isLt.le
    have eq1 := UniformVEnumIn.neighborsPrefix_eq B t V z q A ops pk (i.val + 1) i.isLt
    have mono0 := UniformVEnumIn.take_foldlM_mono B t V z q A i.val i.isLt.le
    have mono1 := UniformVEnumIn.take_foldlM_mono B t V z q A (i.val + 1) i.isLt
    have en := Enum.neighbors_next B t V z q A ops pk i
    have tw0 : TableW a₀ E := UniformVEnumIn.neighborsPrefix_tableW B t V z q A ops pk E tw pkE i.val i.isLt.le
    have wvi : zwidth V[i] ≤ E := wv _ (List.getElem_mem i.isLt)
    have tot_i : (S i.val).localOps + (C5.relax B t z q a₀ V[i]).localOps ≤ F := by
      have e1 : (S (i.val + 1)).localOps = (S i.val).localOps + (C5.relax B t z q a₀ V[i]).localOps := by
        simpa [S, a₀, bind_localOps] using congrArg C5.Run.localOps en
      have e2 : (S (i.val + 1)).localOps ≤ ops + r.localOps := by
        rw [eq1.2.1]; exact Nat.add_le_add_left mono1.1 ops
      dsimp only [r] at e2; omega
    have pk_i : (S i.val).peak.size ≤ X := by
      have e1 : (S i.val).peak ≤ max pk r.peak := by
        rw [eq0.2.2]; exact max_le_max_left pk mono0.2.1
      exact (Nat.size_le_size e1).trans pkW
    have sz0 : a₀.size = n := by
      rw [show a₀ = (S i.val).out from rfl, eq0.1, mono0.2.2, capA]
    have s1 : FragW (Layered.block os) FW
        (fun a => I i.val a ∧ a 200 = (i.val : ℤ) ∧ a 201 = ((V.length - i.val : ℕ) : ℤ) ∧ a 45 = 1)
        (fun b => I i.val b ∧ b Relax.v.val = ((vp + i.val * d : ℕ) : ℤ)) T X := by
      apply ((facetOffsetW Relax.v 200 vp d i.val T X cap addrW (by omega)
        ((Nat.size_le_size i.isLt.le).trans lenW) (by decide)).weaken
        (fun _ h => ⟨h.1.1.frame.input.matrix.columns, h.1.1.frame.input.listPtr, h.2.1⟩) (fun _ => id)).retain toF
      intro _ _ h ab ptr
      exact ⟨⟨h.1.1.keep (ab.mono (toF.trans (Enum.probe_sub ..))), h.1.2.1.keep ab (by decide),
        h.1.2.2.1, h.1.2.2.2.keep ab (by decide) (by decide)⟩, ptr⟩
    have s2 : FragW Relax.body FW (fun b => I i.val b ∧ b Relax.v.val = ((vp + i.val * d : ℕ) : ℤ))
        (I (i.val + 1)) T X := by
      have cells : ∀ (row : Fin m) (col : Fin d), p + row.val * s + 2 * col.val + 2 ≤ T :=
        fun row col => by have := lay.basis row col; omega
      have troom : tp = 0 ∨ tp + 2 * m ≤ T := Or.inr (by have := lay.point; omega)
      have parT : C5.parity (z + V[i]) ≤ T := (C5.parity_bound (z + V[i])).le.trans powT
      have keyW : addressBits dp + addressBits d + d + zwidth (z + V[i]) + 1 ≤ X := by
        have h1 : addressBits dp ≤ T.size := Nat.size_le_size (by omega)
        have h2 : addressBits d ≤ d := size_le_self d
        have h3 : zwidth (z + V[i]) ≤ 2 * E := (zwidth_add z V[i]).trans (by omega)
        have h4 := small_le_arithmeticWords₂ m d E
        omega
      have scope : Relax.changes B t q a₀ (z + V[i]) dp tb ⊆ FW := by
        have b := Enum.relax_sub B t q a₀ (z + V[i]) dp tb
        rwa [sz0] at b
      apply ((relaxW₂ B t z V[i] q a₀ p s tp zp (vp + i.val * d) dp tb (S i.val).localOps (S i.val).peak T X E F
        cap mT dT cells troom (Or.inr (by omega)) (Or.inr (by omega)) (by omega) (sz0 ▸ tableT) (by omega) parT
        addrW sW wb wt wz wvi tw0 qW (by omega) keyW tot_i FX pk_i).weaken
        (P' := fun b => I i.val b ∧ b Relax.v.val = ((vp + i.val * d : ℕ) : ℤ))
        (fun b h =>
          let g := h.1.1
          ⟨⟨g.frame.prices, g.frame.relaxLayout i, g.pointer, h.2, g.frame.trialPtr, g.frame.tablePtr,
            h.1.2.2.1 ▸ g.frame.cap, g.vector, g.frame.input.vecs i, g.lower, h.1.2.1⟩, h.1.2.2.2⟩)
        (fun _ => id)).retain scope
      intro b c h bc out
      refine ⟨h.1.1.keep ((bc.mono scope).mono (Enum.probe_sub ..)), ?_, ?_, ?_⟩
      · simpa only [S, a₀, Enum.neighbors_next, Bind.bind] using out.1
      · simpa only [S, Enum.neighbors_next, Bind.bind, Enum.relax_size] using h.1.2.2.1
      · simpa only [S, a₀, Enum.neighbors_next, Bind.bind] using out.2
    exact s1.seq (s2.seq (FragW.skip FW _ T X))
  have stable (k : ℕ) {a b : Memory} (f : SameOutside (cursors 200 201) a b) (h : I k a) : I k b :=
    ⟨h.1.keep (f.mono (Finset.subset_union_left.trans Finset.subset_union_left)), h.2.1.keep f (by decide),
      h.2.2.1, h.2.2.2.keep f (by decide) (by decide)⟩
  have free (j : ℕ) (e : j = 200 ∨ j = 201 ∨ j = 45) : j ∉ FW := by
    have low : j < 257 := by omega
    refine Finset.notMem_union.mpr ⟨?_, ?_⟩
    · rcases e with rfl | rfl | rfl <;> decide
    · simp [Enum.auxWords, Enum.tableWords, words]
      omega
  have lp := FragW.times 200 201 count row V.length T X I FW (by decide) (by decide) (by decide) (by decide)
    (free _ (by simp)) (free _ (by simp)) (free _ (by simp)) (fun k _ _ => stable k) cap (max_le oneX lenW) each
  exact (lp.weaken (P' := fun a => K a ∧ Slots.At A tb a ∧ MV.Ledger a ops pk)
    (fun _ h => ⟨⟨h.1, h.2.1, capA, h.2.2⟩, h.1.frame.input.listLen, h.1.frame.input.literals.1,
      h.1.frame.input.literals.2.1⟩) (fun _ _ => trivial)).withFragment
    (UniformVEnum.neighborsU B t V p s tp vp zp dp tb n z q A capA ops pk)

theorem extractW₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp dp tb n : ℕ)
    (A : Table d) (capA : A.size = n) (i : Fin A.size) (q : ℚ) (z : Coeff d) (k ops pk T X E F : ℕ)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T) (powT : 2 ^ d ≤ T) (tableT : tb + n * (d + 1) ≤ T)
    (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X) (lenW : V.length.size ≤ X) (remW : (k + 1).size ≤ X)
    (wb : width B ≤ E) (wt : pwidth t ≤ E) (wz : zwidth z ≤ E) (wv : ∀ v ∈ V, zwidth v ≤ E)
    (tw : TableW A E) (qW : Rational.Width q (scoreOperandLimit m d (2 * E)))
    (pkE : (V.foldlM (C5.relax B t z q) (A.setIfInBounds i.val (some (z, false)))).peak ≤ E)
    (polyX : arithmeticWords₂ m d E + T.size ≤ X)
    (tot : ops + (V.foldlM (C5.relax B t z q) (A.setIfInBounds i.val (some (z, false)))).localOps + Walk.lastFee k ≤ F)
    (FX : F.size ≤ X)
    (pkW : (max pk (V.foldlM (C5.relax B t z q) (A.setIfInBounds i.val (some (z, false)))).peak).size ≤ X) :
    let r := V.foldlM (C5.relax B t z q) (A.setIfInBounds i.val (some (z, false)))
    FragW Enum.extract (Enum.coreWrites d n zp dp tb)
      (fun a => UniformVEnum.MarkInput B t V p s tp vp zp dp tb n A i q z a ∧
        a Enum.remaining.val = ((k + 1 : ℕ) : ℤ) ∧ MV.Ledger a ops pk)
      (fun e => Slots.At r.out tb e ∧ r.out.size = n ∧ e Enum.remaining.val = (k : ℤ) ∧
        MV.Ledger e (ops + r.localOps + Walk.lastFee k) (max pk r.peak)) T X := by
  intro r
  let key := Slots.atIndex tb d i.val
  let W := Enum.coreWrites d n zp dp tb
  have hd : d ≤ E := (d_le_width B).trans wb
  have polyOnly : arithmeticWords₂ m d E ≤ X := by omega
  have mem : key ∈ Enum.tableWords d n tb := by
    change key ∈ words tb (n * (d + 1))
    rw [← capA]; simpa only [key, Nat.add_zero] using Slots.member tb i (k := 0) (Nat.zero_le d)
  have scope : Enum.settleWrites d zp key ⊆ W := by
    intro l hit
    rcases Finset.mem_union.mp hit with reg | heap
    · exact Finset.mem_union_left _ ((by decide : Enum.settleRegs ⊆ Enum.coreRegs) reg)
    · rcases Finset.mem_union.mp heap with z' | h
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ z')
      · obtain rfl := Finset.mem_singleton.mp h
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ mem))
  have vals : ∀ j, bits (z j) ≤ X := fun j =>
    ((C5.Widths.coeff_word z j).trans wz).trans (by
      have h4 := small_le_arithmeticWords₂ m d E
      omega)
  have qX : Rational.Width q X := MV.width_mono qW (by
    have h1 := (le_max_right (2 * rowOperandLimit d (2 * E) + 1) (2 * scoreOperandLimit m d (2 * E) + 1)).trans
      ((enumOrigin_bound (m := m) (d := d) (E := E) le_rfl).trans polyOnly)
    omega)
  let P0 (a : Memory) := UniformVEnum.MarkInput B t V p s tp vp zp dp tb n A i q z a ∧
    a Enum.remaining.val = ((k + 1 : ℕ) : ℤ) ∧ MV.Ledger a ops pk
  let P1 (b : Memory) := (UniformVEnum.NeighborInput B t V p s tp vp zp dp tb n z q b ∧
    Slots.At (A.setIfInBounds i.val (some (z, false))) tb b ∧ MV.Ledger b ops pk) ∧
    b Enum.remaining.val = ((k + 1 : ℕ) : ℤ)
  let P2 (c : Memory) := c Enum.remaining.val = ((k + 1 : ℕ) : ℤ) ∧ c 45 = 1 ∧ c 216 = ((ops + r.localOps : ℕ) : ℤ)
  have s1 : FragW (seqs Enum.settleParts) W P0 P1 T X := by
    apply ((settleW B t V p s tp vp zp dp tb n A capA i q z T X cap tableT addrW vals qX).weaken (P' := P0)
      (fun _ h => h.1) (fun _ => id)).retain scope
    intro a b h ab out
    have rg (reg : R) (free : reg.val ∉ Enum.settleRegs) : b reg.val = a reg.val := by
      have f := h.1.frame
      have := f.layout.above; have := f.layout.residual; have := f.ordered
      have low : tb ≤ key := Nat.le_add_right ..
      exact ab _ (by have := reg.isLt; simp [Enum.settleWrites, words, free]; omega)
    exact ⟨⟨⟨h.1.frame.keep (ab.mono scope), out.2.1, out.2.2.1, out.2.2.2⟩, out.1,
      ⟨(rg ledger (by decide)).trans h.2.2.1, (rg peak (by decide)).trans h.2.2.2⟩⟩,
      (rg Enum.remaining (by decide)).trans h.2.1⟩
  have s2 : FragW Enum.neighbors W P1 P2 T X := by
    have tot' : ops + r.localOps ≤ F := by dsimp only [r]; omega
    apply ((neighborsW₂ B t V p s tp vp zp dp tb n z q (A.setIfInBounds i.val (some (z, false))) (by simpa using capA)
      ops pk T X E F cap mT dT powT tableT addrW sW lenW wb wt wz wv (tw.set i.val false wz) qW pkE polyX tot' FX pkW).weaken
      (P' := P1) (fun _ h => h.1) (fun _ => id)).retain (Enum.neighbor_sub ..)
    intro b c h bc out
    have hb := h.1.1.frame
    have hc := hb.keep (bc.mono (Enum.neighbor_sub ..))
    exact ⟨(hb.neighbor_reg bc Enum.remaining (by decide)).trans h.2, hc.input.literals.2.1, out.2.2.1⟩
  have s3 : FragW (seqs (countFee Enum.remaining)) W P2 (fun _ => True) T X := by
    have sub : ({Enum.remaining.val, ledger.val, ctl} : Finset ℕ) ⊆ W :=
      (by decide : ({Enum.remaining.val, ledger.val, ctl} : Finset ℕ) ⊆ Enum.coreRegs).trans Finset.subset_union_left
    exact ((countFeeW Enum.remaining k (ops + r.localOps) T X cap (by decide) (by decide)
      remW ((Nat.size_le_size tot).trans FX)).weaken (fun _ h => h) (fun _ => id)).retain sub
      (fun _ _ _ _ _ => trivial)
  have pre := FragW.append (xs := Enum.settleParts) (ys := [Enum.neighbors]) s1 (s2.seq (FragW.skip W _ T X))
  have full := FragW.append (xs := Enum.settleParts ++ [Enum.neighbors]) (ys := countFee Enum.remaining) pre s3
  exact full.withFragment (UniformVEnum.extractU B t V p s tp vp zp dp tb n A capA i q z k ops pk)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
