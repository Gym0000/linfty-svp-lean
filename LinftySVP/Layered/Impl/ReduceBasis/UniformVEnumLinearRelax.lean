import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumLinearWords
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInRelax

/-! Relaxation of an occupied or empty parity slot at the linear operand width. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open UniformPrepared (FragmentIn)
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

theorem trialW₂ {m d} (B : Mat m d) (t : Point m) (x y : Coeff d) (lo : ℚ) (A : Table d)
    (p s tp xp yp dp tb T X E : ℕ) (lay : Relax.Placement B p s tp xp yp dp tb)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T)
    (cells : ∀ (row : Fin m) (col : Fin d), p + row.val * s + 2 * col.val + 2 ≤ T)
    (troom : tp = 0 ∨ tp + 2 * m ≤ T)
    (xpT : xp = 0 ∨ xp + d ≤ T) (ypT : yp = 0 ∨ yp + d ≤ T) (dpT : dp + d ≤ T)
    (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (wb : width B ≤ E) (wt : pwidth t ≤ E) (wx : zwidth x ≤ E) (wy : zwidth y ≤ E)
    (polyX : arithmeticWords₂ m d E ≤ X)
    (keyW : addressBits dp + addressBits d + d + zwidth (x + y) + 1 ≤ X) :
    FragW (seqs Relax.trialParts) (Relax.trialArea dp d) (Relax.Input B t x y lo A p s tp xp yp dp tb)
      (fun e => CoeffAt e dp (x + y) ∧ e Relax.key.val = (C5.parity (x + y) : ℤ) ∧
        Rational.Pair e Relax.q.val (C5.score B t (x + y))) T X := by
  let z := x + y
  let D := Relax.trialArea dp d
  let P0 := Relax.Input B t x y lo A p s tp xp yp dp tb
  have hi := lay.above
  have hd : d ≤ E := (d_le_width B).trans wb
  have wz : zwidth z ≤ 2 * E := (zwidth_add x y).trans (by omega)
  have numW : UniformPrepared.originWords m d (2 * E) ≤ X :=
    (enumOrigin_bound (m := m) (d := d) (E := E) le_rfl).trans polyX
  have e2X : 2 * E ≤ X := by
    have h4 := small_le_arithmeticWords₂ m d E
    omega
  have vW : ∀ i, bits (x i) ≤ X := fun i => ((C5.Widths.coeff_word x i).trans wx).trans (by omega)
  have zW : ∀ i, bits (y i) ≤ X := fun i => ((C5.Widths.coeff_word y i).trans wy).trans (by omega)
  have sumW : ∀ i, bits (x i + y i) ≤ X := fun i =>
    ((C5.Widths.coeff_word z i).trans wz).trans e2X
  let P1 (b : Memory) := P0 b ∧ CoeffAt b dp z
  let P2 (c : Memory) := P0 c ∧ CoeffAt c dp z
  let P3 (e : Memory) := P0 e ∧ Rational.Pair e 108 (C5.score B t z)
  have pushReg {S : Finset ℕ} (sub : S ⊆ Relax.trialRegisters) : S ⊆ D :=
    sub.trans Finset.subset_union_left
  have keepIn {a b : Memory} {S : Finset ℕ} (h : P0 a) (sub : S ⊆ Relax.registers ∪ words dp d)
      (fr : SameOutside S a b) : P0 b := h.keep (fr.mono sub)
  have s1 : FragW (addZ trial Relax.u Relax.v) D P0 P1 T X := by
    have sub : vecTemps ∪ words dp d ⊆ D :=
      Finset.union_subset_union (by decide : vecTemps ⊆ Relax.trialRegisters) (by rfl)
    apply ((addZW trial Relax.u Relax.v dp xp yp T X x y hi (by decide) (by decide) (by decide)
      (ReadableDuring.left lay.left) (ReadableDuring.left lay.right) cap dpT xpT ypT addrW vW zW sumW).weaken
      (P' := P0) (fun a h => ⟨h.dest, h.leftPtr, h.rightPtr, h.prices.matrix.columns, h.prices.matrix.columns,
        h.prices.literals, h.left, h.right⟩) (fun _ => id)).retain sub
    intro a b h ab vec
    exact ⟨keepIn h (Finset.union_subset_union (by decide : vecTemps ⊆ Relax.registers) (by rfl)) ab, vec⟩
  have s2 : FragW (keyOf trial Relax.key) D P1 P2 T X := by
    apply ((FragW.ofIn (UniformPrepared.keyIn z trial Relax.key dp hi) dpT keyW).weaken (P' := P1)
      (fun b h => ⟨h.1.dest, h.1.prices.matrix.columns, h.1.prices.literals, fun j => by
        rcases h.2 with h0 | h0
        · omega
        · exact h0.2 j⟩) (fun _ _ => trivial)).retain (pushReg (by decide))
    intro b c h bc _
    exact ⟨keepIn h.1 ((by decide : keyWrites Relax.key ⊆ Relax.registers).trans Finset.subset_union_left) bc,
      h.2.keep (by decide : 256 ≤ 257) (bc.mono (by decide))⟩
  have s3 : FragW (scoreCode target trial) D P2 P3 T X := by
    apply ((scoreFlexW B t z target trial p s tp dp T X (2 * E) (by decide) (by decide) cap mT dT cells
      (Or.inr dpT) troom addrW sW (wb.trans (by omega)) wz (wt.trans (by omega)) numW).weaken (P' := P2)
      (fun c h => ⟨h.1.prices.matrix, h.1.prices.point, h.2, h.1.prices.ptr, h.1.dest, h.1.prices.literals⟩)
      (fun _ => id)).retain (pushReg (by decide))
    intro c e h ce val
    exact ⟨keepIn h.1 ((by decide : locals 110 ⊆ Relax.registers).trans Finset.subset_union_left) ce, val⟩
  have qW : Rational.Width (C5.score B t z) (scoreOperandLimit m d (2 * E)) :=
    score_width_le B t z (2 * E) (wb.trans (by omega)) wz (wt.trans (by omega))
  have Kx : scoreOperandLimit m d (2 * E) ≤ X := by
    have := (le_max_right (2 * rowOperandLimit d (2 * E) + 1) (2 * scoreOperandLimit m d (2 * E) + 1)).trans numW
    omega
  have s4 : FragW (Layered.block (qmov Relax.q metric)) D P3 (fun _ => True) T X := by
    apply FragW.block
    · intro w hT hX e h
      have hi' := cap.trans hT
      have qn : e 108 = (C5.score B t z).num := h.2.num
      have qd : e 109 = ((C5.score B t z).den : ℤ) := h.2.den
      have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
      have wn : bits (C5.score B t z).num ≤ (w.env 0).width := (qW.num.trans Kx).trans hX
      have wd : addressBits (C5.score B t z).den ≤ (w.env 0).width := (qW.den.trans Kx).trans hX
      simp [qmov, mov, zero, Relax.q, metric, safeBlock, safeOp, Named.Op.lower, bank, Op.eval, Op.instruction,
        memoryAddresses, operands, Finsupp.update_apply, h.1.prices.literals.1, qn, qd, w0, wn, wd]
      all_goals omega
    · intro e _
      exact ⟨(evalBlock_frame (by simp [qmov, mov, Relax.q, writesIn, Named.Op.lower, bank, Op.writeAddress])).mono
        (pushReg (by decide : ({188, 189} : Finset ℕ) ⊆ Relax.trialRegisters)), trivial⟩
  exact (s1.seq (s2.seq (s3.seq (s4.seq (FragW.skip D _ T X))))).withFragment
    (UniformVEnum.trialU B t x y lo A p s tp xp yp dp tb lay)

/-! ### `Relax.occupiedParts`, `Relax.inspect`, and `Relax.decisionParts` -/

theorem occupiedW₂ {m d} (B : Mat m d) (t : Point m) (w : Coeff d) (x : ℚ) (p s tp k T X E : ℕ)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T)
    (cells : ∀ (row : Fin m) (col : Fin d), p + row.val * s + 2 * col.val + 2 ≤ T)
    (troom : tp = 0 ∨ tp + 2 * m ≤ T) (kT : k + 1 + d ≤ T)
    (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (wb : width B ≤ E) (wt : pwidth t ≤ E) (ww : zwidth w ≤ E)
    (xW : Rational.Width x (scoreOperandLimit m d (2 * E)))
    (polyX : arithmeticWords₂ m d E ≤ X) :
    FragW (seqs Relax.occupiedParts) Relax.occupiedWrites
      (fun a => Prices B t p s tp a ∧ a Relax.slot.val = (k : ℤ) ∧ CoeffAt a (k + 1) w ∧ Rational.Pair a 188 x)
      (fun _ => True) T X := by
  let D := Relax.occupiedWrites
  let K := scoreOperandLimit m d (2 * E)
  have numW : UniformPrepared.originWords m d (2 * E) ≤ X :=
    (enumOrigin_bound (m := m) (d := d) (E := E) le_rfl).trans polyX
  have scoreK : 2 * K + 1 ≤ X := (le_max_right ..).trans numW
  have cwW : UniformPrepared.coeffWords w ≤ X := (enumArithmetic_bounds (m := m) (d := d) (E := E) ww).2.2.2.2.trans polyX
  let P0 (a : Memory) := Prices B t p s tp a ∧ a Relax.slot.val = (k : ℤ) ∧ CoeffAt a (k + 1) w ∧ Rational.Pair a 188 x
  let P1 (b : Memory) := Prices B t p s tp b ∧ b Relax.old.val = ((k + 1 : ℕ) : ℤ) ∧ CoeffAt b (k + 1) w ∧ Rational.Pair b 188 x
  let P2 (e : Memory) := Rational.Pair e 188 x ∧ Rational.Pair e 108 (C5.score B t w)
  have s1 : FragW (op (.add Relax.old Relax.slot MV.one)) D P0 P1 T X := by
    have wk : bits (k : ℤ) ≤ X := (Nat.size_le_size (by omega : k ≤ T)).trans addrW
    have w1 : bits (1 : ℤ) ≤ X := (Nat.size_le_size (by omega : 1 ≤ T)).trans addrW
    apply ((addWordW Relax.old Relax.slot MV.one k 1 T X cap wk w1).weaken (P' := P0)
      (fun _ h => ⟨h.2.1, h.1.literals.2.1⟩) (fun _ h => by simpa [Nat.cast_add] using h)).retain (by decide)
    intro _ _ h fr ptr
    exact ⟨h.1.keep fr (by decide) (by decide), ptr, h.2.2.1.bank fr (by decide),
      keepPair fr (by decide) (by decide) h.2.2.2⟩
  have s2 : FragW (coeffWidth Relax.old Relax.oldWidth) D P1 P1 T X := by
    apply ((FragW.ofIn (UniformPrepared.coeffWidthIn Relax.old Relax.oldWidth (k + 1) T X w (by decide) (by decide)
      (by decide) (by decide) cap (Or.inr kT) addrW cwW) le_rfl le_rfl).weaken (P' := P1)
      (fun b h => ⟨h.1.literals, h.1.matrix.columns, h.2.1, h.2.2.1⟩) (fun _ _ => trivial)).retain (by decide)
    intro b c h bc _
    exact ⟨h.1.keep bc (by decide) (by decide), (bc _ (by decide)).trans h.2.1,
      h.2.2.1.keep (by decide : 256 ≤ 257) (bc.mono (by decide)), keepPair bc (by decide) (by decide) h.2.2.2⟩
  have s3 : FragW (scoreCode target Relax.old) D P1 P2 T X := by
    apply ((scoreFlexW B t w target Relax.old p s tp (k + 1) T X (2 * E) (by decide) (by decide) cap mT dT cells
      (Or.inr kT) troom addrW sW (wb.trans (by omega)) (ww.trans (by omega)) (wt.trans (by omega)) numW).weaken
      (P' := P1) (fun c h => ⟨h.1.matrix, h.1.point, h.2.2.1, h.1.ptr, h.2.1, h.1.literals⟩) (fun _ => id)).retain
      (by decide : locals 110 ⊆ D)
    intro c e h ce val
    exact ⟨keepPair ce (by decide) (by decide) h.2.2.2, val⟩
  have wScore : Rational.Width (C5.score B t w) K :=
    score_width_le B t w (2 * E) (wb.trans (by omega)) (ww.trans (by omega)) (wt.trans (by omega))
  have s4 : FragW Relax.compareOld D P2 (fun _ => True) T X := by
    apply qltW Relax.q metric x (C5.score B t w) K T X (by decide) (by decide) (by decide) (by decide) cap
      xW wScore scoreK (fun _ h => h.1) (fun _ h => h.2) (by decide) (by decide)
      (fun _ _ h fr => ⟨keepPair fr (by decide) (by decide) h.1, keepPair fr (by decide) (by decide) h.2⟩)
      (fun _ _ => trivial)
    · intro _; exact (FragW.skip D _ T X).weaken (fun _ => id) (fun _ _ => trivial)
    · intro _
      exact (FragW.ofIn (constIn Relax.improve 0 T X cap (Nat.zero_le X) P2) le_rfl le_rfl).retain
        (by decide : ({194} : Finset ℕ) ⊆ D) (fun _ _ _ _ _ => trivial)
  exact s1.seq (s2.seq (s3.seq (s4.seq (FragW.skip D _ T X))))

theorem inspectW₂ {m d} (B : Mat m d) (t : Point m) (A : Table d) (p s tp tb T X E : ℕ)
    (i : Fin A.size) (x : ℚ)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T)
    (cells : ∀ (row : Fin m) (col : Fin d), p + row.val * s + 2 * col.val + 2 ≤ T)
    (troom : tp = 0 ∨ tp + 2 * m ≤ T) (tableT : tb + A.size * (d + 1) ≤ T) (hp : 257 < tb)
    (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (wb : width B ≤ E) (wt : pwidth t ≤ E) (tw : TableW A E)
    (xW : Rational.Width x (scoreOperandLimit m d (2 * E)))
    (polyX : arithmeticWords₂ m d E ≤ X) :
    FragW Relax.inspect Relax.inspectWrites (UniformVEnum.Probe B t A p s tp tb i.val x) (fun _ => True) T X := by
  let D := Relax.inspectWrites
  let P := UniformVEnum.Probe B t A p s tp tb i.val x
  let k := Slots.atIndex tb d i.val
  obtain ⟨low, kT, iT⟩ := slotIndex_bounds i tableT
  have kh : 257 < k := hp.trans_le low
  let tag := Pop.tag A[i]
  have tagW : bits tag ≤ X := by
    have h1 : bits (Pop.tag A[i]) ≤ 2 := tag_bits A[i]
    have h4 := small_le_arithmeticWords₂ m d E
    dsimp only [tag]; omega
  have s1 : FragW (Slots.entry Relax.slot Relax.key) D P (fun b => P b ∧ b Relax.slot.val = (k : ℤ)) T X := by
    apply ((FragW.ofIn (UniformPrepared.slotEntryIn Relax.slot Relax.key tb d i.val T X (by decide) cap addrW
      (show k ≤ T by omega) (by omega) iT) le_rfl le_rfl).weaken (P' := P)
      (fun a h => ⟨h.tablePtr, h.prices.matrix.columns, h.key, h.prices.literals.2.1⟩) (fun _ => id)).retain
      (by decide : ({48, 192} : Finset ℕ) ⊆ D)
    intro a b h ab ptr
    exact ⟨h.keep ab, ptr⟩
  have s2 : FragW (op (.load flag Relax.slot)) D (fun b => P b ∧ b Relax.slot.val = (k : ℤ))
      (fun c => P c ∧ c Relax.slot.val = (k : ℤ) ∧ c flag.val = tag) T X := by
    apply ((FragW.ofIn (UniformPrepared.loadAtIn flag Relax.slot k T X tag cap (by omega)
      ((Nat.size_le_size (by omega : k ≤ T)).trans addrW) tagW) le_rfl le_rfl).weaken
      (fun b h => ⟨h.2, Pop.slot_tag (h.1.cells.entries i)⟩) (fun _ => id)).retain
      (by decide : ({47} : Finset ℕ) ⊆ D)
    intro b c h bc tg
    exact ⟨h.1.keep bc, (bc _ (by decide)).trans h.2, tg⟩
  have s3 : FragW (.ifPos flag (seqs Relax.occupiedParts) .skip) D
      (fun c => P c ∧ c Relax.slot.val = (k : ℤ) ∧ c flag.val = tag) (fun _ => True) T X := by
    apply FragW.branch (x := tag) cap tagW (fun _ h => h.2.2) (by decide) (fun _ _ => trivial)
    · intro on
      cases eq : A[i] with
      | none => simp [tag, eq, Pop.tag] at on
      | some entry =>
        obtain ⟨w, live⟩ := entry
        have ww : zwidth w ≤ E := tw w (mem_tableValues A i eq)
        apply ((occupiedW₂ B t w x p s tp k T X E cap mT dT cells troom kT addrW sW wb wt ww xW polyX).weaken
          (fun c h => by
            have slot := h.1.cells.entries i
            rw [eq] at slot
            exact ⟨h.1.prices, h.2.1, Or.inr ⟨by omega, slot.2⟩, h.1.value⟩) (fun _ => id)).retain
          (by decide : Relax.occupiedWrites ⊆ D) (fun _ _ _ _ _ => trivial)
    · intro _
      exact (FragW.skip D _ T X).weaken (fun _ => id) (fun _ _ => trivial)
  exact s1.seq (s2.seq (s3.seq (FragW.skip D _ T X)))

theorem decisionW₂ {m d} (B : Mat m d) (t : Point m) (A : Table d) (p s tp tb i T X E : ℕ) (x : ℚ)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T)
    (cells : ∀ (row : Fin m) (col : Fin d), p + row.val * s + 2 * col.val + 2 ≤ T)
    (troom : tp = 0 ∨ tp + 2 * m ≤ T) (tableT : tb + A.size * (d + 1) ≤ T) (hp : 257 < tb)
    (iT : i ≤ T) (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (wb : width B ≤ E) (wt : pwidth t ≤ E) (tw : TableW A E)
    (xW : Rational.Width x (scoreOperandLimit m d (2 * E)))
    (polyX : arithmeticWords₂ m d E ≤ X) :
    FragW (seqs Relax.decisionParts) Relax.inspectWrites (UniformVEnum.Probe B t A p s tp tb i x)
      (Relax.Decision B t x A tb i) T X := by
  let D := Relax.inspectWrites
  let P := UniformVEnum.Probe B t A p s tp tb i x
  let os : Ops := [.const Relax.oldWidth 0, .const Relax.improve 1]
  have oneX : 1 ≤ X := (Nat.size_le_size (by omega : 1 ≤ T)).trans addrW
  have szT := tableSize_le_top tableT
  have diffW : bits ((A.size : ℤ) - (i : ℤ)) ≤ X :=
    (bits_le_size (n := T) (by omega)).trans addrW
  have s1 : FragW (Layered.block os) D P P T X := by
    apply FragW.block
    · intro w hT hX _ _
      have w1 : bits (1 : ℤ) ≤ (w.env 0).width := (by decide : bits (1 : ℤ) = 1) ▸ (oneX.trans hX)
      simp [os, Relax.oldWidth, Relax.improve, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction,
        memoryAddresses, operands, show bits (0 : ℤ) ≤ _ from Nat.zero_le _, w1] <;> omega
    · intro a h
      have fr : SameOutside {193, 194} a (evalBlock os a) :=
        evalBlock_frame (by simp [os, Relax.oldWidth, Relax.improve, writesIn, Named.Op.lower, bank, Op.writeAddress])
      exact ⟨fr.mono (by decide), h.keep fr⟩
  have s2 : FragW (op (.sub flag slots Relax.key)) D P (fun c => P c ∧ c flag.val = (A.size : ℤ) - (i : ℤ)) T X := by
    apply ((subWordW flag slots Relax.key A.size i T X cap
      ((Nat.size_le_size szT).trans addrW) ((Nat.size_le_size iT).trans addrW)).weaken (P' := P)
      (fun _ h => ⟨h.size, h.key⟩) (fun _ => id)).retain (by decide)
    exact fun _ _ h fr out => ⟨h.keep fr, out⟩
  have s3 : FragW (.ifPos flag Relax.inspect (op (.const Relax.improve 0))) D
      (fun c => P c ∧ c flag.val = (A.size : ℤ) - (i : ℤ)) (fun _ => True) T X := by
    apply FragW.branch (x := (A.size : ℤ) - (i : ℤ)) cap diffW (fun _ h => h.2) (by decide) (fun _ _ => trivial)
    · intro pos
      have inside : i < A.size := by omega
      exact (inspectW₂ B t A p s tp tb T X E ⟨i, inside⟩ x cap mT dT cells troom tableT hp addrW sW wb wt tw xW polyX).weaken
        (fun _ h => h.1) (fun _ => id)
    · intro _
      exact (FragW.ofIn (constIn Relax.improve 0 T X cap (Nat.zero_le X) _) le_rfl le_rfl).retain
        (by decide : ({194} : Finset ℕ) ⊆ D) (fun _ _ _ _ _ => trivial)
  exact (s1.seq ((s2.seq s3).seq (FragW.skip D _ T X))).withFragment
    (UniformVEnum.decisionU B t A p s tp tb i x)

/-! ### `Relax.billParts`, `tagCopy`, `Relax.commitCode`, and `Relax.body` -/

theorem relaxBillW₂ {m d} (B : Mat m d) (t : Point m) (x y : Coeff d) (lo : ℚ) (A : Table d)
    (p s tp xp yp dp tb ops pk T X E F : ℕ)
    (cap : 257 ≤ T) (xpT : xp = 0 ∨ xp + d ≤ T) (ypT : yp = 0 ∨ yp + d ≤ T) (addrW : T.size ≤ X)
    (wb : width B ≤ E) (wx : zwidth x ≤ E) (wy : zwidth y ≤ E) (polyX : arithmeticWords₂ m d E ≤ X)
    (tot : ops + arithmeticFee (Relax.price B t x y A) ≤ F) (FX : F.size ≤ X) (pkX : pk.size ≤ X) :
    let old := Relax.priorWidth A[C5.parity (x + y)]?.join
    FragW (seqs Relax.billParts) Relax.chargeWrites
      (fun a => Relax.Input B t x y lo A p s tp xp yp dp tb a ∧ MV.Ledger a ops pk ∧ a Relax.oldWidth.val = (old : ℤ))
      (fun b => MV.Ledger b (ops + arithmeticFee (Relax.price B t x y A)) (max pk (Relax.price B t x y A))) T X := by
  intro old
  let D := Relax.chargeWrites
  let n := Relax.price B t x y A
  have cwX : UniformPrepared.coeffWords x ≤ X := (enumArithmetic_bounds (m := m) (d := d) (E := E) wx).2.2.2.2.trans polyX
  have cwY : UniformPrepared.coeffWords y ≤ X := (enumArithmetic_bounds (m := m) (d := d) (E := E) wy).2.2.2.2.trans polyX
  have nF := (arithmeticFee_input_le n).trans (le_trans (Nat.le_add_left ..) tot)
  let P0 (a : Memory) := Relax.Input B t x y lo A p s tp xp yp dp tb a ∧ MV.Ledger a ops pk ∧ a Relax.oldWidth.val = (old : ℤ)
  let P1 (b : Memory) := P0 b ∧ b 140 = (zwidth x : ℤ)
  let P2 (c : Memory) := P1 c ∧ c 141 = (zwidth y : ℤ)
  let P3 (e : Memory) := MV.Ledger e ops pk ∧ Literals e ∧ e widthArg.val = (n : ℤ)
  have keepIn {a b : Memory} {S : Finset ℕ} (h : Relax.Input B t x y lo A p s tp xp yp dp tb a)
      (sub : S ⊆ Relax.registers) (fr : SameOutside S a b) :=
    h.keep (fr.mono (sub.trans Finset.subset_union_left))
  have s1 : FragW (coeffWidth Relax.u 140) D P0 P1 T X := by
    apply ((FragW.ofIn (UniformPrepared.coeffWidthIn Relax.u 140 xp T X x (by decide) (by decide) (by decide) (by decide)
      cap xpT addrW cwX) le_rfl le_rfl).weaken (P' := P0)
      (fun a h => ⟨h.1.prices.literals, h.1.prices.matrix.columns, h.1.leftPtr, h.1.left⟩) (fun _ => id)).retain
      (by decide : insert 140 (locals 67) ⊆ D)
    intro a b h ab xw
    exact ⟨⟨keepIn h.1 (by decide) ab, h.2.1.keep ab (by decide) (by decide), (ab _ (by decide)).trans h.2.2⟩, xw⟩
  have s2 : FragW (coeffWidth Relax.v 141) D P1 P2 T X := by
    apply ((FragW.ofIn (UniformPrepared.coeffWidthIn Relax.v 141 yp T X y (by decide) (by decide) (by decide) (by decide)
      cap ypT addrW cwY) le_rfl le_rfl).weaken (P' := P1)
      (fun b h => ⟨h.1.1.prices.literals, h.1.1.prices.matrix.columns, h.1.1.rightPtr, h.1.1.right⟩) (fun _ => id)).retain
      (by decide : insert 141 (locals 67) ⊆ D)
    intro b c h bc yw
    exact ⟨⟨⟨keepIn h.1.1 (by decide) bc, h.1.2.1.keep bc (by decide) (by decide),
      (bc _ (by decide)).trans h.1.2.2⟩, (bc 140 (by decide)).trans h.2⟩, yw⟩
  let sumOps : Ops := [.add widthArg MV.wb MV.wt, .add widthArg widthArg 140,
    .add widthArg widthArg 141, .add widthArg widthArg Relax.oldWidth]
  have s3 : FragW (Layered.block sumOps) D P2 P3 T X := by
    apply ((widthArgW (width B) (pwidth t) [(140, zwidth x), (141, zwidth y), (Relax.oldWidth, old)] T X cap
      (by simpa [n, Relax.price, old, Nat.add_assoc] using (Nat.size_le_size nF).trans FX)
      (by simp [List.forall_mem_cons, List.forall_mem_singleton, widthArg, Relax.oldWidth])).weaken (P' := P2)
      (fun _ h => ⟨h.1.1.1.prices.basisWidth, h.1.1.1.prices.pointWidth, by
        simpa [List.forall_mem_cons] using
          And.intro h.1.2 (And.intro h.2 h.1.1.2.2)⟩) (fun _ => id)).retain (by decide)
    intro _ _ h fr out
    exact ⟨h.1.1.2.1.keep fr (by decide) (by decide),
      local_literals (fr.mono (by decide : ({154} : Finset ℕ) ⊆ locals 155)) h.1.1.1.prices.literals,
      by simpa [n, Relax.price, old, Nat.add_assoc] using out⟩
  have s4 : FragW charge D P3 (fun _ => True) T X :=
    (chargeW n ops pk F T X cap tot FX pkX P3 (fun _ h => h.2.2) (fun _ h => h.1) (fun _ h => h.2.1)).retain
      (by decide : billWrites ⊆ D) (fun _ _ _ _ _ => trivial)
  exact (s1.seq (s2.seq (s3.seq (s4.seq (FragW.skip D _ T X))))).withFragment
    (UniformVEnum.relaxBillU B t x y lo A p s tp xp yp dp tb ops pk)

theorem commitW₂ {m d} (B : Mat m d) (t : Point m) (x y : Coeff d) (lo : ℚ) (A : Table d)
    (p s tp xp yp dp tb T X E : ℕ) (lay : Relax.Placement B p s tp xp yp dp tb)
    (cap : 257 ≤ T) (tableT : tb + A.size * (d + 1) ≤ T) (addrW : T.size ≤ X)
    (wb : width B ≤ E) (wt : pwidth t ≤ E) (wx : zwidth x ≤ E) (wy : zwidth y ≤ E)
    (loW : Rational.Width lo (scoreOperandLimit m d (2 * E))) (polyX : arithmeticWords₂ m d E ≤ X) :
    FragW Relax.commitCode (Relax.commitWrites B t lo A (x + y) tb)
      (UniformVEnum.CommitInput B t x y lo A p s tp xp yp dp tb)
      (fun v => Slots.At (Relax.resultTable B t lo A (x + y)) tb v) T X := by
  let z := x + y
  let q := C5.score B t z
  let i := C5.parity z
  let P := UniformVEnum.CommitInput B t x y lo A p s tp xp yp dp tb
  let K := scoreOperandLimit m d (2 * E)
  let D := Relax.commitWrites B t lo A z tb
  have hd : d ≤ E := (d_le_width B).trans wb
  have wz : zwidth z ≤ 2 * E := (zwidth_add x y).trans (by omega)
  have numW : UniformPrepared.originWords m d (2 * E) ≤ X :=
    (enumOrigin_bound (m := m) (d := d) (E := E) le_rfl).trans polyX
  have qW : Rational.Width q K :=
    score_width_le B t z (2 * E) (wb.trans (by omega)) wz (wt.trans (by omega))
  have impW : bits (if Relax.eligible B t q A i then (1 : ℤ) else 0) ≤ X := by
    split_ifs
    · exact (by decide : bits (1 : ℤ) = 1) ▸ ((Nat.size_le_size (by omega : 1 ≤ T)).trans addrW)
    · exact Nat.zero_le _
  have ctlD : ctl ∈ D := Finset.mem_union_left _ (by decide : ctl ∈ insert 190 vecTemps)
  have body : FragW Relax.commitCode D P (fun _ => True) T X := by
    apply FragW.branch (x := if Relax.eligible B t q A i then (1 : ℤ) else 0) cap impW
      (fun _ h => h.decision.improves) ctlD (fun _ _ => trivial)
    · intro on
      have ok : Relax.eligible B t q A i = true := by
        cases he : Relax.eligible B t q A i <;> simp [he] at on ⊢
      have ix : i < A.size := by
        by_contra no; simp [Relax.eligible, no] at ok
      let k := Slots.atIndex tb d i
      obtain ⟨loK, kT, _⟩ := slotIndex_bounds (⟨i, ix⟩ : Fin A.size) tableT
      have sep : dp + d ≤ k := lay.table.trans loK
      have vals : ∀ j, bits (z j) ≤ X := fun j =>
        ((C5.Widths.coeff_word z j).trans wz).trans (by
          have h4 := small_le_arithmeticWords₂ m d E
          omega)
      apply qltW Relax.q Relax.lo q lo K T X (by decide) (by decide) (by decide) (by decide) cap
        qW loW ((le_max_right ..).trans numW) (fun _ h => h.value) (fun _ h => h.input.lower)
        ((by decide : ({47, 48, 49} : Finset ℕ) ⊆ insert 190 vecTemps).trans Finset.subset_union_left) ctlD
        (fun _ _ h f => h.keepComparison f)
        (fun _ _ => trivial)
      · intro _; exact (FragW.skip D _ T X).weaken (fun _ => id) (fun _ _ => trivial)
      · intro hnot
        have acc : Relax.accept B t lo A z = true := by
          have hlo : lo ≤ q := le_of_not_gt hnot
          dsimp only [q, i] at ok hlo
          simp [Relax.accept, ok, hlo]
        have sub : Relax.storeWrites k d ⊆ D := by
          simp [D, Relax.commitWrites, acc, Relax.storeWrites, k, i]
        exact ((tagCopyW trial (by decide) (by decide) z dp k T X lay.above sep cap kT addrW vals).weaken
          (fun a h => ⟨h.decision.location ix, h.input.dest, h.input.prices.matrix.columns,
            h.input.prices.literals, h.vec⟩) (fun _ => id)).retain sub (fun _ _ _ _ _ => trivial)
    · intro _; exact (FragW.skip D _ T X).weaken (fun _ => id) (fun _ _ => trivial)
  exact body.withFragment (UniformVEnum.commitU B t x y lo A p s tp xp yp dp tb lay)

theorem relaxW₂ {m d} (B : Mat m d) (t : Point m) (x y : Coeff d) (lo : ℚ) (A : Table d)
    (p s tp xp yp dp tb ops pk T X E F : ℕ)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T)
    (cells : ∀ (row : Fin m) (col : Fin d), p + row.val * s + 2 * col.val + 2 ≤ T)
    (troom : tp = 0 ∨ tp + 2 * m ≤ T)
    (xpT : xp = 0 ∨ xp + d ≤ T) (ypT : yp = 0 ∨ yp + d ≤ T) (dpT : dp + d ≤ T)
    (tableT : tb + A.size * (d + 1) ≤ T) (hp : 257 < tb)
    (parT : C5.parity (x + y) ≤ T) (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (wb : width B ≤ E) (wt : pwidth t ≤ E) (wx : zwidth x ≤ E) (wy : zwidth y ≤ E)
    (tw : TableW A E) (loW : Rational.Width lo (scoreOperandLimit m d (2 * E)))
    (polyX : arithmeticWords₂ m d E ≤ X)
    (keyW : addressBits dp + addressBits d + d + zwidth (x + y) + 1 ≤ X)
    (tot : ops + (C5.relax B t x lo A y).localOps ≤ F) (FX : F.size ≤ X) (pkX : pk.size ≤ X) :
    let r := C5.relax B t x lo A y
    FragW Relax.body (Relax.changes B t lo A (x + y) dp tb)
      (fun a => Relax.Input B t x y lo A p s tp xp yp dp tb a ∧ MV.Ledger a ops pk)
      (fun b => Slots.At r.out tb b ∧ MV.Ledger b (ops + r.localOps) (max pk r.peak)) T X := by
  intro r
  by_cases lay : Relax.Placement B p s tp xp yp dp tb
  swap; · exact FragW.vacuous (fun _ h => lay h.1.placement)
  let z := x + y
  let q := C5.score B t z
  let idx := C5.parity z
  let D := Relax.changes B t lo A z dp tb
  have high := lay.above
  have wz : zwidth z ≤ 2 * E := (zwidth_add x y).trans (by omega)
  have qW : Rational.Width q (scoreOperandLimit m d (2 * E)) :=
    score_width_le B t z (2 * E) (wb.trans (by omega)) wz (wt.trans (by omega))
  have tot' : ops + arithmeticFee (Relax.price B t x y A) ≤ F := by
    simpa [r, Relax.model_eq, C5.arithmetic] using tot
  let P0 (a : Memory) := Relax.Input B t x y lo A p s tp xp yp dp tb a ∧ MV.Ledger a ops pk
  let P1 (b : Memory) := Relax.Input B t x y lo A p s tp xp yp dp tb b ∧ MV.Ledger b ops pk ∧
    CoeffAt b dp z ∧ b Relax.key.val = (idx : ℤ) ∧ Rational.Pair b Relax.q.val q
  let P2 (c : Memory) := Relax.Input B t x y lo A p s tp xp yp dp tb c ∧ MV.Ledger c ops pk ∧
    CoeffAt c dp z ∧ Relax.Decision B t q A tb idx c ∧ Rational.Pair c Relax.q.val q
  let P3 := UniformVEnum.CommitInput B t x y lo A p s tp xp yp dp tb
  have toD {S : Finset ℕ} (sub : S ⊆ Relax.registers) : S ⊆ D :=
    (sub.trans Finset.subset_union_left).trans Finset.subset_union_left
  have s1 : FragW (seqs Relax.trialParts) D P0 P1 T X := by
    have sub : Relax.trialArea dp d ⊆ D :=
      (Finset.union_subset_union (by decide : Relax.trialRegisters ⊆ Relax.registers) (by rfl)).trans Finset.subset_union_left
    apply ((trialW₂ B t x y lo A p s tp xp yp dp tb T X E lay cap mT dT cells troom xpT ypT dpT addrW sW
      wb wt wx wy polyX keyW).weaken (P' := P0) (fun _ h => h.1) (fun _ => id)).retain sub
    intro a b h ab v
    have ab' := ab.mono (Finset.union_subset_union (by decide : Relax.trialRegisters ⊆ Relax.registers) (by rfl))
    have cash := h.2.keep ab
      (by simp [Relax.trialArea, Relax.trialRegisters, locals, ledger, words, show ctl = 256 from rfl]; omega)
      (by simp [Relax.trialArea, Relax.trialRegisters, locals, peak, words, show ctl = 256 from rfl]; omega)
    exact ⟨h.1.keep ab', cash, v.1, v.2.1, v.2.2⟩
  have s2 : FragW (seqs Relax.decisionParts) D P1 P2 T X := by
    apply ((decisionW₂ B t A p s tp tb idx T X E q cap mT dT cells troom tableT hp parT addrW sW wb wt tw qW polyX).weaken
      (P' := P1) (fun _ h => ⟨h.1.prices, h.1.cells, h.1.tablePtr, h.1.capacity, h.2.2.2.1, h.2.2.2.2⟩) (fun _ => id)).retain
      (toD (by decide))
    intro b c h bc dec
    exact ⟨h.1.keep (bc.mono ((by decide : Relax.inspectWrites ⊆ Relax.registers).trans Finset.subset_union_left)),
      h.2.1.keep bc (by decide) (by decide),
      h.2.2.1.keep (by decide : 256 ≤ 257) (bc.mono (by decide)), dec,
      keepPair bc (by decide) (by decide) h.2.2.2.2⟩
  have s3 : FragW (seqs Relax.billParts) D P2 P3 T X := by
    apply ((relaxBillW₂ B t x y lo A p s tp xp yp dp tb ops pk T X E F cap xpT ypT addrW wb wx wy polyX tot' FX pkX).weaken
      (P' := P2) (fun _ h => ⟨h.1, h.2.1, h.2.2.2.1.cost⟩) (fun _ _ => trivial)).retain (toD (by decide))
    intro c e h ce _
    exact ⟨h.1.keep (ce.mono ((by decide : Relax.chargeWrites ⊆ Relax.registers).trans Finset.subset_union_left)),
      h.2.2.1.keep (by decide : 256 ≤ 257) (ce.mono (by decide)),
      h.2.2.2.1.keep ce (by decide) (by decide) (by decide),
      keepPair ce (by decide) (by decide) h.2.2.2.2⟩
  have s4 : FragW Relax.commitCode D P3 (fun _ => True) T X :=
    (commitW₂ B t x y lo A p s tp xp yp dp tb T X E lay cap tableT addrW wb wt wx wy loW polyX).retain
      Finset.subset_union_right (fun _ _ _ _ _ => trivial)
  have full : FragW Relax.body D P0 (fun _ => True) T X :=
    FragW.append s1 (FragW.append s2 (FragW.append s3 (s4.seq (FragW.skip D _ T X))))
  exact full.withFragment (UniformVEnum.relaxU B t x y lo A p s tp xp yp dp tb ops pk)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
