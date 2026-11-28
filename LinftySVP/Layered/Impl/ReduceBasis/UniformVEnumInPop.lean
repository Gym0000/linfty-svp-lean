import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInCharge
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInMetric

/-! Window execution of `Pop.pending`, `Pop.visit`, and `Pop.body` (`popIndexW`). -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

/-- A branch whose guard word is bounded through the entry facts. -/
theorem FragW.branch' {a t : Text} {D : Finset ℕ} {P Q : Memory → Prop} {T X : ℕ} {r : R} {x : ℤ}
    (cap : 257 ≤ T) (wx : ∀ u, P u → bits x ≤ X) (read : ∀ u, P u → u r.val=x)
    (hc : ctl∈D) (stable : ∀ u, Q u → Q (u.update ctl 1))
    (on : 0<x → FragW a D P Q T X) (off : ¬0<x → FragW t D P Q T X) : FragW (.ifPos r a t) D P Q T X := by
  intro w hT hX u hu
  exact FragW.branch (P := fun v => P v ∧ v = u) cap (wx u hu) (fun v hv => read v hv.1) hc stable
    (fun h => (on h).weaken (fun _ hv => hv.1) (fun _ => id))
    (fun h => (off h).weaken (fun _ hv => hv.1) (fun _ => id)) w hT hX u ⟨hu, rfl⟩

/-- Width of the current pending minimum. -/
def BestW {d} (x : Pop.Best d) (K : ℕ) : Prop := ∀ l q w, x=some (l,q,w) → Rational.Width q K

theorem BestW.select {d} {x : Pop.Best d} {K : ℕ} (h : BestW x K) (i : ℕ) {q : ℚ} (z : Coeff d)
    (hq : Rational.Width q K) : BestW (Pop.select x i q z) K := by
  intro l q' w e
  cases x with
  | none => simp [Pop.select] at e; rw [← e.2.1]; exact hq
  | some y =>
    obtain ⟨l0,q0,w0⟩ := y
    simp only [Pop.select] at e
    split_ifs at e
    · simp at e; rw [← e.2.1]; exact hq
    · exact h l q' w e

/-- The frame of all pending-visit pieces before the selection. -/
def visitE : Finset ℕ := locals 140 ∪ {151,154,216,217}

structure PendBase {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (r : C5.Run (Pop.Best d)) (i slot p s tp tb n : ℕ)
    (u : Memory) : Prop where
  prices : Prices B t p s tp u
  idx : u 148=(i : ℤ)
  vec : CoeffAt u (slot+1) z
  sel : Pop.Selected u r.out
  loc : Pop.Located tb d n u

theorem PendBase.keep {m d B t z r i slot p s tp tb n u v} (h : @PendBase m d B t z r i slot p s tp tb n u)
    {E : Finset ℕ} (sub : E ⊆ visitE) (fr : SameOutside E u v) : PendBase B t z r i slot p s tp tb n v := by
  have f := fr.mono sub
  exact ⟨h.prices.keep f (by decide) (by decide),(f 148 (by decide)).trans h.idx,
    h.vec.keep (le_refl 257) (f.mono (by decide)),Pop.selected_keep h.sel f (by decide) (by decide) (by decide)
      (by decide) (by decide),h.loc.keep f (by decide) (by decide)⟩

theorem score_width_le {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (L : ℕ) (hwb : width B ≤ L)
    (hwz : zwidth z ≤ L) (hwt : pwidth t ≤ L) : Rational.Width (C5.score B t z) (scoreOperandLimit m d L) := by
  have value := score_prefix_width B z t m le_rfl hwb hwz hwt
  have s0 : Rational.Width (C5.score B t z) (scoreWidth m d L) := by
    simpa [qsum_full,C5.score,FasterSVP.GDD26.normSq,dotProduct,pow_two] using value
  exact MV.width_mono s0 (by unfold scoreOperandLimit; omega)

theorem pendingW {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (r : C5.Run (Pop.Best d))
    (i slot p s tp tb n T X L F : ℕ) (hi : 257 < slot)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T)
    (cells : ∀ (row : Fin m) (col : Fin d), p + row.val * s + 2 * col.val + 2 ≤ T)
    (troom : tp = 0 ∨ tp + 2 * m ≤ T) (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (hwb : width B ≤ L) (hwz : zwidth z ≤ L) (hwt : pwidth t ≤ L)
    (numW : UniformPrepared.originWords m d L ≤ X) (meterW : UniformPrepared.coeffWords z ≤ X)
    (vecT : slot + 1 + d ≤ T) (iT : i ≤ T) (tableT : tb + n * (d + 1) ≤ T)
    (best : BestW r.out (scoreOperandLimit m d L))
    (tot : r.localOps + arithmeticFee (width B + pwidth t + zwidth z) ≤ F) (FX : F.size ≤ X) (pkX : r.peak.size ≤ X) :
    FragW Pop.pending Pop.visitWrites
      (fun a => Prices B t p s tp a ∧ a 150 = (slot : ℤ) ∧ a 148 = (i : ℤ) ∧ CoeffAt a (slot + 1) z ∧
        Pop.Selected a r.out ∧ Ledger a r.localOps r.peak ∧ Pop.Located tb d n a)
      (fun b => Pop.Selected b (Pop.whenPending B t r i z).out ∧
        Ledger b (Pop.whenPending B t r i z).localOps (Pop.whenPending B t r i z).peak) T X := by
  refine FragW.withSpec (D' := Pop.visitWrites) (Q' := fun _ => True) ?_
    (fun a h => Pop.pending_path B t z i slot h.1 hi h.2.1 h.2.2.1 h.2.2.2.1 r h.2.2.2.2.1 h.2.2.2.2.2.1)
  let K := scoreOperandLimit m d L
  have WF := (arithmeticFee_input_le (width B + pwidth t + zwidth z)).trans
    (le_trans (Nat.le_add_left ..) tot)
  have scoreK : 2 * K + 1 ≤ X := (le_max_right ..).trans numW
  let D := Pop.visitWrites
  have vE : visitE ⊆ D := by decide
  let Base := PendBase B t z r i slot p s tp tb n
  let S1 (u : Memory) := Base u ∧ Ledger u r.localOps r.peak ∧ u 151 = ((slot + 1 : ℕ) : ℤ)
  have m1 : FragW (op (.add 151 150 MV.one)) D
      (fun a => Prices B t p s tp a ∧ a 150 = (slot : ℤ) ∧ a 148 = (i : ℤ) ∧ CoeffAt a (slot + 1) z ∧
        Pop.Selected a r.out ∧ Ledger a r.localOps r.peak ∧ Pop.Located tb d n a) S1 T X := by
    have wslot : bits (slot : ℤ) ≤ X := (Nat.size_le_size (by omega : slot ≤ T)).trans addrW
    have oneX : bits (1 : ℤ) ≤ X := (Nat.size_le_size (by omega : 1 ≤ T)).trans addrW
    refine ((addWordW 151 150 MV.one slot 1 T X cap wslot oneX).weaken
      (fun _ h => ⟨h.2.1, h.1.literals.2.1⟩) (fun _ h => by simpa [Nat.cast_add] using h)).retain (by decide) ?_
    intro _ _ h fr ptr
    exact ⟨(PendBase.mk h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2).keep (by decide) fr,
      h.2.2.2.2.2.1.keep fr (by decide) (by decide), ptr⟩
  let S2 (u : Memory) := S1 u ∧ Rational.Pair u 108 (C5.score B t z)
  have m2 : FragW (scoreCode target 151) D S1 S2 T X := by
    apply ((scoreFlexW B t z target 151 p s tp (slot + 1) T X L (by decide) (by decide) cap mT dT cells
      (Or.inr vecT) troom addrW sW hwb hwz hwt numW).weaken
      (fun u h => ⟨h.1.prices.matrix, h.1.prices.point, h.1.vec, h.1.prices.ptr, h.2.2, h.1.prices.literals⟩)
      (fun _ => id)).retain ((by decide : locals 110 ⊆ visitE).trans vE)
    intro a b h fr q
    exact ⟨⟨h.1.keep (by decide) fr, h.2.1.keep fr (by decide) (by decide), (fr 151 (by decide)).trans h.2.2⟩, q⟩
  let S3 (u : Memory) := S2 u ∧ u 139 = (zwidth z : ℤ)
  have m3 : FragW (coeffWidth 151 139) D S2 S3 T X := by
    apply ((FragW.ofIn (UniformPrepared.coeffWidthIn 151 139 (slot + 1) T X z (by decide) (by decide) (by decide)
      (by decide) cap (Or.inr vecT) addrW meterW) le_rfl le_rfl).weaken
      (fun u h => ⟨h.1.1.prices.literals, h.1.1.prices.matrix.columns, h.1.2.2, h.1.1.vec⟩) (fun _ => id)).retain
      ((by decide : insert (139 : ℕ) (locals 67) ⊆ visitE).trans vE)
    intro a b h fr q
    exact ⟨⟨⟨h.1.1.keep (by decide) fr, h.1.2.1.keep fr (by decide) (by decide), (fr 151 (by decide)).trans h.1.2.2⟩,
      keepPair fr (by decide) (by decide) h.2⟩, q⟩
  let S4 (u : Memory) := S2 u ∧ u widthArg.val = ((width B + pwidth t + zwidth z) : ℤ)
  have m4 : FragW (Layered.block [.add widthArg wb wt, .add widthArg widthArg 139]) D S3 S4 T X := by
    have wide := (Nat.size_le_size WF).trans FX
    apply ((widthArgW (width B) (pwidth t) [(139, zwidth z)] T X cap wide
      (by simp [List.forall_mem_singleton, widthArg])).weaken (P' := S3)
      (fun _ h => ⟨h.1.1.1.prices.basisWidth, h.1.1.1.prices.pointWidth, by simpa using h.2⟩)
      (fun _ => id)).retain (by decide)
    intro _ _ h fr arg
    exact ⟨⟨⟨h.1.1.1.keep (by decide) fr, h.1.1.2.1.keep fr (by decide) (by decide),
      (fr 151 (by decide)).trans h.1.1.2.2⟩, keepPair fr (by decide) (by decide) h.1.2⟩, arg⟩
  let S5 (u : Memory) := Base u ∧ u 151 = ((slot + 1 : ℕ) : ℤ) ∧ Rational.Pair u 108 (C5.score B t z)
  have m5 : FragW charge D S4 S5 T X := by
    apply ((chargeW (width B + pwidth t + zwidth z) r.localOps r.peak F T X cap tot FX pkX S4 (fun _ h => h.2) (fun _ h => h.1.1.2.1)
      (fun _ h => h.1.1.1.prices.literals)).retain ((by decide : billWrites ⊆ visitE).trans vE))
    intro a b h fr _
    exact ⟨h.1.1.1.keep (by decide) fr, (fr 151 (by decide)).trans h.1.1.2.2, keepPair fr (by decide) (by decide) h.1.2⟩
  have scoreW' := score_width_le B t z L hwb hwz hwt
  have takeW : FragW Pop.take D S5 (fun _ => True) T X := by
    apply FragW.block
    · intro w hT hX u h
      have sc := h.2.2
      have c148 : u 148 = (i : ℤ) := h.1.idx
      have lt := h.1.prices.literals
      have rda {k : ℕ} (hk : k ≤ T) : addressBits k ≤ (w.env 0).width := word_le addrW hX hk
      have nW := scoreW'.num; have dW : addressBits (C5.score B t z).den ≤ K := scoreW'.den
      simp [Pop.take, qmov, mov, zero, Pop.score, Pop.winner, Pop.index, metric, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction,
        Op.eval, memoryAddresses, operands, Finsupp.update_apply, sc.num, sc.den, h.2.1, c148, lt.1]
      all_goals repeat' apply And.intro
      all_goals first | omega | exact rda (by omega)
    · intro u _
      exact ⟨evalBlock_frame (by simp [Pop.take,qmov,mov,Pop.score,Pop.winner,Pop.index,D,Pop.visitWrites,Pop.writes,
        writesIn,Named.Op.lower,bank,Op.writeAddress,locals]),trivial⟩
  have m6 : FragW Pop.selectCode D S5 (fun _ => True) T X := by
    apply FragW.branch' (x := (UniformVEnum.popped tb r.out : ℤ)) cap
    · intro u h
      have e := UniformVEnum.popped_at h.1.sel h.1.loc
      rcases h.1.loc with h0|⟨j,_,hj⟩
      · have h1 : (UniformVEnum.popped tb r.out : ℤ)=0 := e.symm.trans h0
        rw [h1]; exact Nat.zero_le _
      · have h1 : (UniformVEnum.popped tb r.out : ℤ)=((Slots.atIndex tb d j.val+1 : ℕ) : ℤ) := e.symm.trans hj
        rw [h1]
        have room := (slotIndex_bounds j tableT).2.1
        exact (Nat.size_le_size (by omega : Slots.atIndex tb d j.val + 1 ≤ T)).trans addrW
    · intro u h; exact UniformVEnum.popped_at h.1.sel h.1.loc
    · decide
    · intro _ _; trivial
    · intro pos
      cases eo : r.out with
      | none => simp [eo,UniformVEnum.popped] at pos
      | some y =>
        obtain ⟨l,q,w⟩ := y
        apply qltW metric Pop.score (C5.score B t z) q K T X (by decide) (by decide) (by decide) (by decide) cap
          scoreW' (best l q w eo) scoreK (fun _ h => h.2.2) (fun u h => by have s := h.1.sel; rw [eo] at s; exact s.2.1)
          (by decide) (by decide) ?_ (fun _ _ => trivial)
        · intro _; exact takeW
        · intro _; exact (FragW.skip D _ T X).weaken (fun _ h => h) (fun _ _ => trivial)
        · intro u v h fr
          exact ⟨h.1.keep (by decide) fr,(fr 151 (by decide)).trans h.2.1,keepPair fr (by decide) (by decide) h.2.2⟩
    · intro _; exact takeW
  exact m1.seq (m2.seq (m3.seq (m4.seq (m5.seq (m6.seq (FragW.skip D _ T X))))))

theorem update_localOps {m d} (B : Mat m d) (t : Point m) (r : C5.Run (Pop.Best d)) (i : ℕ)
    (e : Option (Coeff d × Bool)) : r.localOps ≤ (Pop.update B t r i e).localOps := by
  rcases e with _|⟨z,_|_⟩ <;> simp [Pop.update,Pop.whenPending,bind_localOps]

theorem update_peak {m d} (B : Mat m d) (t : Point m) (r : C5.Run (Pop.Best d)) (i : ℕ)
    (e : Option (Coeff d × Bool)) : r.peak ≤ (Pop.update B t r i e).peak := by
  rcases e with _|⟨z,_|_⟩ <;> simp [Pop.update,Pop.whenPending,bind_peak]

theorem scanned_mono {m d} (B : Mat m d) (t : Point m) (A : Table d) (ops pk : ℕ) {k j : ℕ} (kj : k ≤ j)
    (jn : j ≤ A.size) : (Pop.scanned B t A ops pk k).localOps ≤ (Pop.scanned B t A ops pk j).localOps ∧
      (Pop.scanned B t A ops pk k).peak ≤ (Pop.scanned B t A ops pk j).peak := by
  induction j with
  | zero => obtain rfl : k=0 := by omega
            exact ⟨le_rfl,le_rfl⟩
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le kj with rfl|lt
    · exact ⟨le_rfl,le_rfl⟩
    · obtain ⟨a,b⟩ := ih (by omega) (by omega)
      have e := Pop.next B t A ops pk ⟨j,by omega⟩
      simp only at e
      rw [e]
      exact ⟨a.trans (update_localOps ..),b.trans (update_peak ..)⟩

theorem scanned_best {m d} (B : Mat m d) (t : Point m) (A : Table d) (ops pk K : ℕ)
    (live : ∀ (i : Fin A.size) z, A[i]=some (z,true) → Rational.Width (C5.score B t z) K) :
    ∀ k ≤ A.size, BestW (Pop.scanned B t A ops pk k).out K := by
  intro k
  induction k with
  | zero => intro _ l q w e; simp [Pop.scanned,Pop.initial] at e
  | succ k ih =>
    intro kn
    have e := Pop.next B t A ops pk ⟨k,by omega⟩
    simp only at e
    rw [e]
    have h := ih (by omega)
    cases eq : A[(⟨k,by omega⟩ : Fin A.size)] with
    | none => simpa [Pop.update,bind_out,paid] using h
    | some x =>
      obtain ⟨z,b⟩ := x
      cases b with
      | false => simpa [Pop.update,bind_out,paid] using h
      | true =>
        simp only [Pop.update,Pop.whenPending,bind_out,C5.arithmetic]
        exact h.select _ z (live _ z eq)

theorem visitW {m d} (B : Mat m d) (t : Point m) (A : Table d) (p s tp tb T X L F : ℕ) (i : Fin A.size)
    (r : C5.Run (Pop.Best d))
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T)
    (cells : ∀ (row : Fin m) (col : Fin d), p + row.val * s + 2 * col.val + 2 ≤ T)
    (troom : tp = 0 ∨ tp + 2 * m ≤ T) (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (hwb : width B ≤ L) (hwt : pwidth t ≤ L)
    (numW : UniformPrepared.originWords m d L ≤ X) (tableT : tb + A.size * (d + 1) ≤ T) (hp : 257 < tb)
    (entryW : ∀ z b, A[i] = some (z, b) → zwidth z ≤ L ∧ UniformPrepared.coeffWords z ≤ X)
    (best : BestW r.out (scoreOperandLimit m d L))
    (tot : (Pop.update B t r i.val A[i]).localOps ≤ F) (FX : F.size ≤ X) (pkX : r.peak.size ≤ X) :
    FragW Pop.visit Pop.visitWrites
      (fun u => UniformVEnum.PopInput B t A p s tp tb u ∧ u 148 = (i.val : ℤ) ∧ UniformVEnum.PopAcc tb A.size r u)
      (UniformVEnum.PopAcc tb A.size (Pop.update B t r i.val A[i])) T X := by
  let k := Slots.atIndex tb d i.val
  obtain ⟨low, kT, iT⟩ := slotIndex_bounds i tableT
  have kh : 257 < k := hp.trans_le low
  let D := Pop.visitWrites
  let P0 (u : Memory) := UniformVEnum.PopInput B t A p s tp tb u ∧ u 148 = (i.val : ℤ) ∧ UniformVEnum.PopAcc tb A.size r u
  have keepP {a b : Memory} (h : P0 a) {E : Finset ℕ} (sub : E ⊆ ({47, 48, 150, 151} : Finset ℕ)) (fr : SameOutside E a b) : P0 b := by
    have f' := fr.mono sub
    have f := f'.mono (by decide : ({47, 48, 150, 151} : Finset ℕ) ⊆ Pop.writes)
    exact ⟨h.1.keep f, (f' 148 (by decide)).trans h.2.1, h.2.2.keep f'⟩
  have e1 : FragW (Slots.entry 150 148) D P0 (fun u => P0 u ∧ u 150 = (k : ℤ)) T X := by
    apply ((FragW.ofIn (UniformPrepared.slotEntryIn 150 148 tb d i.val T X (by decide) cap addrW
      (show k ≤ T by omega) (by omega) iT)
      le_rfl le_rfl).weaken (fun u h => ⟨h.1.tablePtr, h.1.prices.matrix.columns, h.2.1, h.1.prices.literals.2.1⟩)
      (fun _ => id)).retain (by decide)
    intro a b h fr q
    exact ⟨keepP h (by decide) fr, q⟩
  let tag := Pop.tag A[i]
  have tagW : bits (tag - 1) ≤ X := by
    have h2 := (Nat.size_le_size cap).trans addrW
    have : bits (tag - 1) ≤ 2 := by simp only [tag]; rcases A[i] with _ | ⟨_, _ | _⟩ <;> simp only [Pop.tag] <;> decide
    have : (257 : ℕ).size = 9 := by decide
    omega
  have e2 : FragW (Layered.block [.load 151 150, .sub flag 151 MV.one]) D (fun u => P0 u ∧ u 150 = (k : ℤ))
      (fun u => P0 u ∧ u 150 = (k : ℤ) ∧ u flag.val = tag - 1) T X := by
    apply FragW.block
    · intro w hT hX u h
      have tg : u k = tag := Pop.slot_tag (h.1.1.cells.entries i)
      have lt := h.1.1.prices.literals
      have rda {n : ℕ} (hn : n ≤ T) : addressBits n ≤ (w.env 0).width := word_le addrW hX hn
      have t1 : bits tag ≤ (w.env 0).width := by
        dsimp only [tag]
        have := tag_bits A[i]; have := (Nat.size_le_size cap).trans addrW
        have : (257 : ℕ).size = 9 := by decide
        omega
      simp [flag, MV.one, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, Op.eval, memoryAddresses, operands,
        Finsupp.update_apply, h.2, tg, lt.2.1, show k ≠ 151 by omega]
      all_goals repeat' apply And.intro
      all_goals first | omega | exact rda (by omega) | exact t1 | exact tagW.trans hX
    · intro u h
      have c150 : u 150 = (k : ℤ) := h.2
      have tg : u k = tag := Pop.slot_tag (h.1.1.cells.entries i)
      have lt := h.1.1.prices.literals
      have fr : SameOutside {47, 151} u (evalBlock [.load 151 150, .sub flag 151 MV.one] u) :=
        evalBlock_frame (by simp [flag, writesIn, Named.Op.lower, bank, Op.writeAddress])
      refine ⟨fr.mono (by decide), keepP h.1 (by decide) fr, (fr 150 (by decide)).trans c150, ?_⟩
      simp [flag, MV.one, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, c150, tg, lt.2.1, show k ≠ 151 by omega]
  have e3 : FragW (.ifPos flag Pop.pending (op (.add ledger ledger two))) D
      (fun u => P0 u ∧ u 150 = (k : ℤ) ∧ u flag.val = tag - 1) (fun _ => True) T X := by
    apply FragW.branch (x := tag - 1) cap tagW (fun _ h => h.2.2) (by decide) (fun _ _ => trivial)
    · intro on
      obtain ⟨z, eq⟩ : ∃ z, A[i] = some (z, true) := by
        cases eq : A[i] with
        | none => simp [tag, eq, Pop.tag] at on
        | some x => obtain ⟨z, b⟩ := x; cases b <;> simp_all [tag, Pop.tag]
      obtain ⟨wz, mz⟩ := entryW z true eq
      have tot' : r.localOps + arithmeticFee (width B + pwidth t + zwidth z) ≤ F := by
        simpa [Pop.update, Pop.whenPending, eq, bind_localOps, C5.arithmetic] using tot
      apply (pendingW B t z r i.val k p s tp tb A.size T X L F kh cap mT dT cells troom addrW sW hwb wz hwt numW mz (by omega) iT
        tableT best tot' FX pkX).weaken _ (fun _ _ => trivial)
      intro u h
      have slot := h.1.1.cells.entries i
      rw [eq] at slot
      exact ⟨h.1.1.prices, h.2.1, h.1.2.1, Or.inr ⟨by omega, slot.2⟩, h.1.2.2.selected, h.1.2.2.bill, h.1.2.2.located⟩
    · intro off
      have tot' : r.localOps + 2 ≤ F := by
        cases eq : A[i] with
        | none => simpa [Pop.update, eq, bind_localOps, paid] using tot
        | some x =>
          obtain ⟨z, b⟩ := x
          cases b with
          | false => simpa [Pop.update, eq, bind_localOps, paid] using tot
          | true => simp [tag, eq, Pop.tag] at off
      have wops : bits (r.localOps : ℤ) ≤ X := (Nat.size_le_size (by omega : r.localOps ≤ F)).trans FX
      have wtwo : bits (2 : ℤ) ≤ X := (Nat.size_le_size (by omega : 2 ≤ F)).trans FX
      exact ((addWordW ledger ledger two r.localOps 2 T X cap wops wtwo).weaken
        (fun _ h => ⟨h.1.2.2.bill.1, h.1.1.prices.literals.2.2⟩) (fun _ _ => trivial)).retain
        (by decide : ({216} : Finset ℕ) ⊆ D) (fun _ _ _ _ _ => trivial)
  exact (e1.seq (e2.seq (e3.seq (FragW.skip D _ T X)))).withFragment (UniformVEnum.popVisitU B t A p s tp tb i r)

theorem popIndexW {m d} (B : Mat m d) (t : Point m) (A : Table d) (p s tp tb ops pk T X L F : ℕ)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T)
    (cells : ∀ (row : Fin m) (col : Fin d), p + row.val * s + 2 * col.val + 2 ≤ T)
    (troom : tp = 0 ∨ tp + 2 * m ≤ T) (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (hwb : width B ≤ L) (hwt : pwidth t ≤ L)
    (numW : UniformPrepared.originWords m d L ≤ X)
    (tableT : tb + A.size * (d + 1) ≤ T) (hp : 257 < tb)
    (entriesW : ∀ z ∈ tableValues A, zwidth z ≤ L ∧ UniformPrepared.coeffWords z ≤ X)
    (tot : ops + (C5.popIndex B t A).localOps ≤ F) (FX : F.size ≤ X)
    (pkW : (max pk (C5.popIndex B t A).peak).size ≤ X) :
    FragW Pop.body Pop.writes
      (fun u => UniformVEnum.PopInput B t A p s tp tb u ∧ MV.Ledger u ops pk)
      (fun v => Pop.Selected v (C5.popIndex B t A).out ∧ Pop.Located tb d A.size v ∧
        MV.Ledger v (ops + (C5.popIndex B t A).localOps) (max pk (C5.popIndex B t A).peak)) T X := by
  let res := Pop.scanned B t A ops pk
  let I (k : ℕ) (u : Memory) := UniformVEnum.PopInput B t A p s tp tb u ∧ UniformVEnum.PopAcc tb A.size (res k) u
  have liveScore : ∀ (i : Fin A.size) z, A[i] = some (z, true) →
      Rational.Width (C5.score B t z) (scoreOperandLimit m d L) := fun i z eq =>
    score_width_le B t z L hwb (entriesW z (mem_tableValues A i eq)).1 hwt
  have visit (i : Fin A.size) : FragW Pop.visit Pop.visitWrites
      (fun u => I i.val u ∧ u 148 = (i.val : ℤ) ∧ u 149 = ((A.size - i.val : ℕ) : ℤ) ∧ u 45 = 1)
      (I (i.val + 1)) T X := by
    have hm1 := scanned_mono B t A ops pk (Nat.succ_le_of_lt i.isLt) le_rfl
    have hm0 := scanned_mono B t A ops pk i.isLt.le le_rfl
    have ef := Pop.full B t A ops pk
    have htot : (Pop.update B t (res i.val) i.val A[i]).localOps ≤ F :=
      le_trans (by simpa only [res, Pop.next B t A ops pk i, ef] using hm1.1) tot
    have hpk : (res i.val).peak.size ≤ X := by
      have : (res i.val).peak ≤ max pk (C5.popIndex B t A).peak := by
        simpa [res, ef] using hm0.2
      exact (Nat.size_le_size this).trans pkW
    apply ((visitW B t A p s tp tb T X L F i (res i.val) cap mT dT cells troom addrW sW hwb hwt numW
      tableT hp (fun z b eq => entriesW z (mem_tableValues A i eq))
      (scanned_best B t A ops pk (scoreOperandLimit m d L) liveScore i.val i.isLt.le) htot FX hpk).weaken
      (fun _ h => ⟨h.1.1, h.2.1, h.1.2⟩) (fun _ => id)).retain (by rfl)
    intro a b h fr v
    exact ⟨h.1.1.keep (fr.mono Pop.visit_sub), by simpa only [res, Pop.next] using v⟩
  have stable (k : ℕ) {a b : Memory} (f : SameOutside (cursors 148 149) a b) (h : I k a) : I k b :=
    ⟨h.1.keep (f.mono (by decide)), h.2.keep f⟩
  have oneX : 1 ≤ X := (Nat.size_le_size (show 1 ≤ T by omega)).trans addrW
  have lp := FragW.times 148 149 slots Pop.visit A.size T X I Pop.visitWrites (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (fun k _ _ => stable k) cap
    (max_le oneX ((Nat.size_le_size (tableSize_le_top tableT)).trans addrW)) visit
  let os := qset Pop.score 0 ++ [.const Pop.winner 0, .const Pop.index 0]
  let P (a : Memory) := UniformVEnum.PopInput B t A p s tp tb a ∧ MV.Ledger a ops pk
  have ini : FragW (Layered.block os) Pop.writes P
      (fun b => I 0 b ∧ b slots.val = (A.size : ℤ) ∧ b 44 = 0 ∧ b 45 = 1) T X := by
    apply FragW.block
    · intro w hT hX _ _
      have w1 : bits (1 : ℤ) ≤ (w.env 0).width := (by decide : bits (1 : ℤ) = 1) ▸ (oneX.trans hX)
      simp [os, qset, Pop.score, Pop.winner, Pop.index, safeBlock, safeOp, Named.Op.lower, bank,
        Op.instruction, memoryAddresses, operands, show bits (0 : ℤ) ≤ _ from Nat.zero_le _, w1] <;> omega
    · intro a h
      let b := evalBlock os a
      have fr : SameOutside {144, 145, 146, 147} a b := evalBlock_frame
        (by simp [os, qset, Pop.score, Pop.winner, Pop.index, writesIn, Named.Op.lower, bank, Op.writeAddress])
      have f := fr.mono (by decide : ({144, 145, 146, 147} : Finset ℕ) ⊆ Pop.writes)
      have hb := h.1.keep f
      have no : b Pop.winner.val = 0 := by
        simp [b, os, qset, Pop.score, Pop.winner, Pop.index, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply]
      exact ⟨f, ⟨hb, no, h.2.keep fr (by decide) (by decide), Or.inl no⟩, hb.size, hb.prices.literals.1, hb.prices.literals.2.1⟩
  exact (ini.seq ((lp.retain (by decide : cursors 148 149 ∪ Pop.visitWrites ⊆ Pop.writes) (fun _ _ _ _ v => v)).seq
    (FragW.skip Pop.writes _ T X))).withFragment (UniformVEnum.popIndexU B t A p s tp tb ops pk)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
