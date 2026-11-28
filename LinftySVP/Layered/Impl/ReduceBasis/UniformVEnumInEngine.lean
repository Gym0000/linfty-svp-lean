import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInCollect

/-! Window-only execution facts for the VEnum kernels. `FragW t D P Q T X`
asks for a real run in every window of height at least `T` and operand
width at least `X`; the step field of the published budget is recovered by
`ofRuns` from the old existential fragment, so no step bookkeeping is
needed here. Frames and exits come from the very same run. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open UniformPrepared (FragmentIn)

def FragW (t : Text) (D : Finset ℕ) (P Q : Memory → Prop) (T X : ℕ) : Prop :=
  ∀ w : Window, T ≤ w.hi → X ≤ (w.env 0).width → ∀ u, P u → ∃ v k, Steps w t u v k ∧ SameOutside D u v ∧ Q v

namespace FragW
variable {a t s : Text} {D E : Finset ℕ} {P Q S : Memory → Prop} {T X : ℕ}

theorem ofIn {b : Budget} (f : FragmentIn t D P Q b) (top : b.top ≤ T) (wide : b.width ≤ X) :
    FragW t D P Q T X := fun w hT hX u hu => by
  obtain ⟨v,k,st,_,fr,q⟩ := f w ⟨top.trans hT,wide.trans hX⟩ u hu
  exact ⟨v,k,st,fr,q⟩

theorem weaken (f : FragW t D P Q T X) {P' Q' : Memory → Prop} (pre : ∀ u, P' u → P u)
    (post : ∀ v, Q v → Q' v) : FragW t D P' Q' T X := fun w a b u hu => by
  obtain ⟨v,k,st,fr,q⟩ := f w a b u (pre u hu)
  exact ⟨v,k,st,fr,post v q⟩

theorem retain (f : FragW t D P Q T X) (sub : D ⊆ E)
    (post : ∀ u v, P u → SameOutside D u v → Q v → S v) : FragW t E P S T X := fun w a b u hu => by
  obtain ⟨v,k,st,fr,q⟩ := f w a b u hu
  exact ⟨v,k,st,fr.mono sub,post u v hu fr q⟩

theorem seq (f : FragW a D P Q T X) (g : FragW t D Q S T X) : FragW (.seq a t) D P S T X :=
  fun w x y u hu => by
    obtain ⟨v,k,st,fr,q⟩ := f w x y u hu
    obtain ⟨z,j,st',fr',s'⟩ := g w x y v q
    exact ⟨z,k+j,st.seq st',fr.trans fr',s'⟩

theorem skip (D : Finset ℕ) (P : Memory → Prop) (T X : ℕ) : FragW .skip D P P T X :=
  fun w _ _ u hu => ⟨u,0,Steps.skip w u,SameOutside.refl _ _,hu⟩

theorem both (f : FragW t D P Q T X) (spec : SlideMemory.PhysicalRule t E P S) :
    FragW t E P (fun v => Q v ∧ S v) T X := fun w x y u hu => by
  obtain ⟨v,k,st,_,q⟩ := f w x y u hu
  obtain ⟨v',ref,fr,out⟩ := spec u hu
  obtain rfl : v=v' := ref.memory st
  exact ⟨v,k,st,fr,q,out⟩

/-- Runs plus the functional rule of the same text. -/
theorem withSpec {D' Q'} (f : FragW t D' P Q' T X) (spec : SlideMemory.PhysicalRule t D P Q) :
    FragW t D P Q T X := (f.both spec).weaken (fun _ => id) (fun _ h => h.2)

/-- Runs plus an already published existential fragment of the same text. -/
theorem withFragment {D' Q'} (f : FragW t D' P Q' T X) (old : Fragment t D P Q) : FragW t D P Q T X :=
  fun w x y u hu => by
    obtain ⟨v,k,st,_,_⟩ := f w x y u hu
    obtain ⟨B,h⟩ := old
    obtain ⟨v',k',st',_,fr,q⟩ := h B.window B.fits_window u hu
    obtain rfl : v=v' := uniqueMemory st st'
    exact ⟨v,k,st,fr,q⟩

theorem yes {r : R} {x : ℤ} (cap : 257 ≤ T) (wx : bits x ≤ X) (pos : 0<x) (read : ∀ u, P u → u r.val=x)
    (f : FragW a D P Q T X) : FragW (.ifPos r a t) D P Q T X := fun w hT hX u hu => by
  obtain ⟨v,k,st,fr,q⟩ := f w hT hX u hu
  have e := read u hu
  exact ⟨v,_,Steps.ifTrue (e ▸ pos) (by change 256<w.hi; omega) (e ▸ wx.trans hX) st,fr,q⟩

theorem no {r : R} {x : ℤ} (cap : 257 ≤ T) (wx : bits x ≤ X) (off : ¬0<x) (read : ∀ u, P u → u r.val=x)
    (hc : ctl∈D) (stable : ∀ u, Q u → Q (u.update ctl 1)) (f : FragW t D P Q T X) :
    FragW (.ifPos r a t) D P Q T X := fun w hT hX u hu => by
  obtain ⟨v,k,st,fr,q⟩ := f w hT hX u hu
  have e := read u hu
  exact ⟨_,_,Steps.ifFalse (e ▸ off) (by change 256<w.hi; omega) (e ▸ wx.trans hX) st,fr.update hc 1,stable _ q⟩

theorem branch {r : R} {x : ℤ} (cap : 257 ≤ T) (wx : bits x ≤ X) (read : ∀ u, P u → u r.val=x)
    (hc : ctl∈D) (stable : ∀ u, Q u → Q (u.update ctl 1))
    (on : 0<x → FragW a D P Q T X) (off : ¬0<x → FragW t D P Q T X) : FragW (.ifPos r a t) D P Q T X := by
  by_cases h : 0<x
  · exact yes cap wx h read (on h)
  · exact no cap wx h read hc stable (off h)

theorem done {r : R} {x : ℤ} (cap : 257 ≤ T) (wx : bits x ≤ X) (off : ¬0<x) (read : ∀ u, P u → u r.val=x)
    (hc : ctl∈D) (stable : ∀ u, P u → Q (u.update ctl 1)) : FragW (.whilePos r t) D P Q T X :=
  fun w hT hX u hu => by
    have e := read u hu
    exact ⟨_,_,Steps.whileDone (e ▸ off) (by change 256<w.hi; omega) (e ▸ wx.trans hX),
      (SameOutside.refl _ _).update hc 1,stable _ hu⟩

theorem more {r : R} {x : ℤ} (cap : 257 ≤ T) (wx : bits x ≤ X) (pos : 0<x) (read : ∀ u, P u → u r.val=x)
    (hc : ctl∈D) (stable : ∀ u, Q u → Q (u.update ctl 1))
    (f : FragW t D P Q T X) (g : FragW (.whilePos r t) D Q S T X) : FragW (.whilePos r t) D P S T X :=
  fun w hT hX u hu => by
    obtain ⟨v,k,st,fr,q⟩ := f w hT hX u hu
    obtain ⟨z,j,tail,gr,hz⟩ := g w hT hX _ (stable _ q)
    have e := read u hu
    exact ⟨z,_,Steps.whileMore (e ▸ pos) (by change 256<w.hi; omega) (e ▸ wx.trans hX) st tail,
      (fr.update hc 1).trans gr,hz⟩

/-- A model-indexed `while`: the guard is a natural number that strictly
decreases along the chosen successor states. -/
theorem loop {σ : Type*} (r : R) (body : Text) (D : Finset ℕ) (I : σ → Memory → Prop) (Q : Memory → Prop)
    (guard : σ → ℕ) (next : σ → σ) (hc : ctl∈D) (cap : 257 ≤ T) (gw : ∀ s, bits (guard s : ℤ) ≤ X)
    (word : ∀ s u, I s u → u r.val=(guard s : ℤ))
    (reset : ∀ s u, I s u → I s (u.update ctl 1))
    (decreases : ∀ s, 0<guard s → guard (next s)<guard s)
    (step : ∀ s, 0<guard s → FragW body D (I s) (I (next s)) T X)
    (finish : ∀ s u, guard s=0 → I s u → Q (u.update ctl 1)) (s : σ) :
    FragW (.whilePos r body) D (I s) Q T X := by
  induction s using (measure guard).wf.induction with
  | h s ih =>
    by_cases on : 0<guard s
    · exact more (x := (guard s : ℤ)) cap (gw s) (by exact_mod_cast on) (word s) hc (reset (next s))
        (step s on) (ih (next s) (decreases s on))
    · exact done (x := (guard s : ℤ)) cap (gw s) (by exact_mod_cast on) (word s) hc
        (fun u h => finish s u (by omega) h)

theorem block (os : Ops) (safe : ∀ w : Window, T ≤ w.hi → X ≤ (w.env 0).width → ∀ u, P u → safeBlock w os u)
    (effect : ∀ u, P u → SameOutside D u (evalBlock os u) ∧ Q (evalBlock os u)) :
    FragW (Layered.block os) D P Q T X := fun w hT hX u hu =>
  ⟨_,_,Steps.block os (safe w hT hX u hu),effect u hu⟩

theorem atom (o : I) (det : ∀ d, o.lower bank 0 ≠ .fairBit d)
    (safe : ∀ w : Window, T ≤ w.hi → X ≤ (w.env 0).width → ∀ u, P u → safeOp w u (o.lower bank 0))
    (effect : ∀ u, P u → SameOutside D u ((o.lower bank 0).eval u false) ∧ Q ((o.lower bank 0).eval u false)) :
    FragW (op o) D P Q T X := fun w hT hX u hu =>
  ⟨_,_,Steps.atom o det (safe w hT hX u hu),effect u hu⟩

theorem vacuous (none : ∀ u, ¬P u) : FragW t D P Q T X := fun _ _ _ u hu => (none u hu).elim

end FragW

/-- Width facts for natural words bounded by a top address. -/
theorem word_le {T X : ℕ} (addrW : T.size ≤ X) {w : Window} (hX : X ≤ (w.env 0).width) {n : ℕ} (le : n ≤ T) :
    bits (n : ℤ) ≤ (w.env 0).width := (Nat.size_le_size le).trans (addrW.trans hX)

private theorem addWordsSafe {w : Window} {a : Memory} {dst lhs rhs : R} {x y : ℤ}
    (room : 256 < w.hi) (hx : a lhs.val = x) (hy : a rhs.val = y)
    (wx : bits x ≤ (w.env 0).width) (wy : bits y ≤ (w.env 0).width) :
    safeOp w a ((Named.Op.add dst lhs rhs).lower bank 0) := by
  have reg (r : R) := r.isLt.trans room
  simp [safeOp, Named.Op.lower, bank, Op.instruction, memoryAddresses, operands, hx, hy, reg, wx, wy]

private theorem accumulateWidths {w : Window} (dst : R) (room : 256 < w.hi) (rs : List (R × ℕ)) (a : Memory) (n : ℕ)
    (wide : (n + (rs.map Prod.snd).sum).size ≤ (w.env 0).width)
    (acc : a dst.val = (n : ℤ)) (vals : ∀ p ∈ rs, a p.1.val = (p.2 : ℤ))
    (free : ∀ p ∈ rs, p.1.val ≠ dst.val) :
    let os : Ops := rs.map (fun p => .add dst dst p.1)
    safeBlock w os a ∧ SameOutside {dst.val} a (evalBlock os a) ∧
      evalBlock os a dst.val = ((n + (rs.map Prod.snd).sum : ℕ) : ℤ) := by
  induction rs generalizing a n with
  | nil => exact ⟨trivial, SameOutside.refl _ _, acc⟩
  | cons p ps ih =>
    obtain ⟨r, k⟩ := p
    have hval := vals (r, k) (by simp)
    let b := a.update dst.val (((n + k : ℕ) : ℤ))
    have eval : ((Named.Op.add dst dst r).lower bank 0).eval a false = b := by
      simp [b, Named.Op.lower, bank, Op.eval, acc, hval, Nat.cast_add]
    have frame : SameOutside {dst.val} a b := SameOutside.update_singleton a _ _
    have restW : (n + k + (ps.map Prod.snd).sum).size ≤ (w.env 0).width := by
      simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using wide
    have read (j : ℕ) (le : j ≤ n + k + (ps.map Prod.snd).sum) : bits (j : ℤ) ≤ (w.env 0).width :=
      (Nat.size_le_size le).trans restW
    have safe := addWordsSafe (dst := dst) room acc hval (read n (by omega)) (read k (by omega))
    obtain ⟨tail, fr, res⟩ := ih b (n + k) restW (by simp [b, Finsupp.update_apply])
      (fun p hp => (frame _ (by simpa using free p (List.mem_cons_of_mem _ hp))).trans (vals p (List.mem_cons_of_mem _ hp)))
      (fun p hp => free p (List.mem_cons_of_mem _ hp))
    refine ⟨⟨by simp [Named.Op.lower], safe, ?_⟩, ?_, ?_⟩
    · rw [eval]; exact tail
    · change SameOutside {dst.val} a (evalBlock _ (((Named.Op.add dst dst r).lower bank 0).eval a false))
      rw [eval]; exact frame.trans fr
    · simpa only [List.map_cons, List.sum_cons, evalBlock, eval, Nat.add_assoc] using res

theorem addWidthsW (dst : R) (start : ℕ) (rs : List (R × ℕ)) (T X : ℕ)
    (cap : 257 ≤ T) (wide : (start + (rs.map Prod.snd).sum).size ≤ X)
    (free : ∀ p ∈ rs, p.1.val ≠ dst.val) :
    FragW (Layered.block (rs.map (fun p => .add dst dst p.1))) {dst.val}
      (fun a => a dst.val = (start : ℤ) ∧ ∀ p ∈ rs, a p.1.val = (p.2 : ℤ))
      (fun b => b dst.val = ((start + (rs.map Prod.snd).sum : ℕ) : ℤ)) T X := by
  intro w hT hX a ⟨acc, vals⟩
  obtain ⟨safe, frame, out⟩ := accumulateWidths dst (cap.trans hT) rs a start (wide.trans hX) acc vals free
  exact ⟨_, _, Steps.block _ safe, frame, out⟩

/-- Sum the basis, point, and additional operand widths into the charge register. -/
theorem widthArgW (x y : ℕ) (rs : List (R × ℕ)) (T X : ℕ)
    (cap : 257 ≤ T) (wide : (x + y + (rs.map Prod.snd).sum).size ≤ X)
    (free : ∀ p ∈ rs, p.1.val ≠ widthArg.val) :
    FragW (Layered.block (.add widthArg wb wt :: rs.map (fun p => .add widthArg widthArg p.1))) {widthArg.val}
      (fun a => a wb.val = (x : ℤ) ∧ a wt.val = (y : ℤ) ∧ ∀ p ∈ rs, a p.1.val = (p.2 : ℤ))
      (fun b => b widthArg.val = ((x + y + (rs.map Prod.snd).sum : ℕ) : ℤ)) T X := by
  intro w hT hX a ⟨hx, hy, hr⟩
  have room : 256 < w.hi := cap.trans hT
  let b := a.update widthArg.val (((x + y : ℕ) : ℤ))
  have next : ((Named.Op.add widthArg wb wt).lower bank 0).eval a false = b := by
    simp [b, Named.Op.lower, bank, Op.eval, hx, hy, Nat.cast_add]
  have frame : SameOutside {widthArg.val} a b := SameOutside.update_singleton a _ _
  have read (j : ℕ) (le : j ≤ x + y + (rs.map Prod.snd).sum) : bits (j : ℤ) ≤ (w.env 0).width :=
    (Nat.size_le_size le).trans (wide.trans hX)
  have first := addWordsSafe (dst := widthArg) room hx hy (read x (by omega)) (read y (by omega))
  obtain ⟨tail, fr, result⟩ := accumulateWidths widthArg room rs b (x + y) (wide.trans hX)
    (by simp [b, Finsupp.update_apply])
    (fun p hp => (frame _ (by simpa using free p hp)).trans (hr p hp)) free
  have safe : safeBlock w (.add widthArg wb wt :: rs.map (fun p => .add widthArg widthArg p.1)) a :=
    ⟨by simp [Named.Op.lower], first, next ▸ tail⟩
  exact ⟨_, _, Steps.block _ safe, by simpa only [evalBlock, next] using frame.trans fr,
    by simpa only [evalBlock, next] using result⟩

theorem addWordW (dst a b : R) (x y : ℤ) (T X : ℕ) (cap : 257 ≤ T) (wx : bits x ≤ X) (wy : bits y ≤ X) :
    FragW (op (.add dst a b)) {dst.val} (fun u => u a.val = x ∧ u b.val = y) (fun v => v dst.val = x + y) T X := by
  apply FragW.atom _ (by simp [Named.Op.lower])
  · intro w hT hX u ⟨ha, hb⟩
    exact addWordsSafe (dst := dst) (cap.trans hT) ha hb (wx.trans hX) (wy.trans hX)
  · intro u ⟨ha, hb⟩
    exact ⟨by simpa [Named.Op.lower, bank, Op.eval] using SameOutside.update_singleton u dst.val _,
      by simp [Named.Op.lower, bank, Op.eval, ha, hb]⟩

theorem subWordW (dst a b : R) (x y : ℤ) (T X : ℕ) (cap : 257 ≤ T) (wx : bits x ≤ X) (wy : bits y ≤ X) :
    FragW (op (.sub dst a b)) {dst.val} (fun u => u a.val = x ∧ u b.val = y) (fun v => v dst.val = x - y) T X := by
  apply FragW.atom _ (by simp [Named.Op.lower])
  · intro w hT hX u ⟨ha, hb⟩
    have room (r : R) : r.val < w.hi := r.isLt.trans_le (le_trans (by decide : 256 ≤ 257) (cap.trans hT))
    simp [safeOp, Named.Op.lower, bank, Op.instruction, memoryAddresses, operands, ha, hb, room, wx.trans hX, wy.trans hX]
  · intro u ⟨ha, hb⟩
    exact ⟨by simpa [Named.Op.lower, bank, Op.eval] using SameOutside.update_singleton u dst.val _,
      by simp [Named.Op.lower, bank, Op.eval, ha, hb]⟩

theorem movW (dst src : R) (z : ℤ) (T X : ℕ) (cap : 257 ≤ T) (zw : bits z ≤ X) :
    FragW (op (mov dst src)) {dst.val} (fun u => u src.val = z ∧ u 44 = 0) (fun v => v dst.val = z) T X :=
  (addWordW dst src zero z 0 T X cap zw (Nat.zero_le _)).weaken (fun _ h => h) (fun _ h => by simpa using h)

theorem countFeeW (r : R) (k ops T X : ℕ) (cap : 257 ≤ T) (rh : 46 < r.val) (nr : r.val ≠ ledger.val)
    (remW : (k + 1).size ≤ X) (opsW : (ops + Walk.lastFee k).size ≤ X) :
    FragW (seqs (countFee r)) {r.val, ledger.val, ctl}
      (fun a => a r.val = ((k + 1 : ℕ) : ℤ) ∧ a 45 = 1 ∧ a ledger.val = (ops : ℤ)) (fun _ => True) T X := by
  intro w hT hX a ⟨left, lit, cash⟩
  have space : 256 < w.hi := cap.trans hT
  have oneX : bits (1 : ℤ) ≤ X := (Nat.size_le_size (by omega : 1 ≤ k + 1)).trans remW
  obtain ⟨b, _, tick, ab, left'⟩ := subWordW r r MV.one ((k + 1 : ℕ) : ℤ) 1 T X cap remW oneX
    w hT hX a ⟨left, lit⟩
  have leftB : b r.val = (k : ℤ) := by rw [left']; push_cast; omega
  have leftW : bits (b r.val) ≤ (w.env 0).width := leftB ▸
    ((Nat.size_le_size (Nat.le_succ k)).trans remW).trans hX
  have fr : SameOutside {r.val, ledger.val, ctl} a b := ab.mono (by simp)
  cases k with
  | zero =>
    have cashB := (ab ledger.val (by simpa using nr.symm)).trans cash
    have cashW : bits (ops : ℤ) ≤ X := (Nat.size_le_size (Nat.le_add_right ..)).trans opsW
    obtain ⟨c, _, bill, bc, _⟩ := addWordW ledger ledger MV.one (ops : ℤ) 1 T X cap cashW oneX
      w hT hX b ⟨cashB, (ab 45 (by simp; omega)).trans lit⟩
    have branch := Steps.ifFalse (r := r) (a := .skip) (leftB ▸ (by decide : ¬0 < (0 : ℤ))) space leftW bill
    exact ⟨_, _, tick.seq (branch.seq (Steps.skip _ _)),
      (fr.trans (bc.mono (by simp))).update (by simp) 1, trivial⟩
  | succ j =>
    have branch := Steps.ifTrue (r := r) (b := op (inc ledger)) (leftB ▸ (by positivity)) space leftW (Steps.skip w b)
    exact ⟨_, _, tick.seq (branch.seq (Steps.skip _ _)), fr, trivial⟩

theorem facetOffsetW (dst idx : R) (p d i T X : ℕ) (cap : 257 ≤ T) (addrW : T.size ≤ X)
    (room : p + i * d + d ≤ T) (iw : i.size ≤ X) (ne : dst.val ≠ facets.val) :
    FragW (Layered.block [.mul dst idx rank, .add dst facets dst]) {dst.val}
      (fun a => a rank.val = (d : ℤ) ∧ a facets.val = (p : ℤ) ∧ a idx.val = (i : ℤ))
      (fun b => b dst.val = ((p + i * d : ℕ) : ℤ)) T X := by
  apply FragW.block
  · intro w hT hX a ⟨rk, ptr, ix⟩
    have space : 256 < w.hi := cap.trans hT
    have reg (r : R) := r.isLt.trans space
    have wi : addressBits i ≤ (w.env 0).width := iw.trans hX
    have wd : addressBits d ≤ (w.env 0).width := word_le addrW hX (show d ≤ T by omega)
    have wp : addressBits p ≤ (w.env 0).width := word_le addrW hX (show p ≤ T by omega)
    have wm : bits ((i : ℤ) * d) ≤ (w.env 0).width := by
      simpa only [Nat.cast_mul] using word_le addrW hX (show i * d ≤ T by omega)
    simp [safeBlock, safeOp, Named.Op.lower, bank, Op.eval, Op.instruction, memoryAddresses, operands,
      Finsupp.update_apply, ne.symm, rk, ptr, ix, reg, wd, wp, wi, wm]
  · intro a ⟨rk, ptr, ix⟩
    exact ⟨evalBlock_frame (by simp [writesIn, Named.Op.lower, bank, Op.writeAddress]), by
      simp [evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, ne.symm, rk, ptr, ix, Nat.cast_add,
        Nat.cast_mul]⟩

theorem FragW.equiv {t s D P Q T X} (f : FragW t D P Q T X) (e : Impl.Grid.Link.Equiv t s) :
    FragW s D P Q T X := fun w a b u hu => by
  obtain ⟨v, k, st, fr, q⟩ := f w a b u hu
  exact ⟨v, k, Impl.Grid.Link.steps e st, fr, q⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
