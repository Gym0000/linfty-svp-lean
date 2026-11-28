import LinftySVP.Layered.Impl.Leaf.Limit

/-! Forward copy for the retained coordinates and the final result packet.
The unread source suffix survives even when the destination overlaps it on
the left. No old destination word is read. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Copy

open Algorithm Structured Model Kit

def Stored (m : Memory) (base : ℕ) (xs : List ℤ) : Prop :=
  ∀ i (hi : i < xs.length), m (base+i) = xs[i]

structure Cursor (m : Memory) (src dst left : ℕ) : Prop where
  source : m 16 = src
  destination : m 17 = dst
  remaining : m 18 = left

private def body : Ops :=
  [.load 20 16, .store 17 20, .add 16 16 19, .add 17 17 19, .sub 18 18 19]

private def loop : Text := .whilePos 18 (block body)
def code : Text := .seq (.atom (.const 19 1)) loop
def bankWrites : Finset ℕ := {16, 17, 18, 19, 20, 256}
def writes (dst count : ℕ) := bankWrites ∪ Finset.Ico dst (dst+count)

theorem reg_outside {r dst count : ℕ} (bank : r ∉ bankWrites) (before : r < dst) :
    r ∉ writes dst count := by
  simp [writes, bank, Finset.mem_Ico, Nat.not_le.mpr before]

theorem writes_subset {w : Window} {dst count : ℕ} (lo : w.ptr ≤ dst) (hi : dst+count ≤ w.hi) :
    writes dst count ⊆ footprint w := by
  intro i h
  simp [writes, bankWrites, Finset.mem_Ico] at h
  simp [footprint, Finset.mem_Ico]
  omega

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "copy_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    body, evalBlock, safeBlock, safeOp, writesIn, Named.Op.lower, bankAddr, Op.instruction,
    Op.eval, Op.writeAddress, operands, memoryAddresses, Finsupp.update_apply,
    List.mem_cons, List.not_mem_nil, or_false, or_imp, forall_and, forall_eq,
    Fin.coe_ofNat_eq_mod, Nat.reduceMod, Int.toNat_natCast, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico, Nat.reduceEqDiff,
    le_refl, Nat.lt_succ_self, eq_self, true_or, or_true, true_and, ite_true, ite_false,
    writes, bankWrites, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem body_path {w : Window} {m : Memory} {src dst left : ℕ} {z : ℤ}
    (source : 257 < src) (dest : 257 < dst) (srcHi : src < w.hi) (dstHi : dst < w.hi)
    (countHi : left+1 ≤ w.hi) (cur : Cursor m src dst (left+1)) (one : m 19 = 1)
    (read : m src = z) (word : bits z ≤ (w.env 0).width) :
    let u := evalBlock body m
    Steps w (block body) m u 5 ∧ SameOutside (writes dst 1) m u ∧
      Cursor u (src+1) (dst+1) left ∧ u 19 = 1 ∧ u dst = z := by
  obtain ⟨rs,rd,rc⟩ := cur
  have ps := address_word srcHi.le
  have pd := address_word dstHi.le
  have pc := address_word (w := w) countHi
  have po : bits 1 ≤ (w.env 0).width := address_word (w := w) (show 1 ≤ w.hi by omega)
  have srcNext : (src : ℤ)+1 = (src+1 : ℕ) := by omega
  have dstNext : (dst : ℤ)+1 = (dst+1 : ℕ) := by omega
  have dec : ((left+1 : ℕ) : ℤ)-1 = left := by omega
  have low (i : ℕ) (hi : i ≤ 20) : i ≠ dst := by omega
  have srcNonreg : src ≠ 20 := by omega
  have dstNonreg (i : ℕ) (hi : i ≤ 20) : dst ≠ i := by omega
  have regDst : dst ∈ Finset.Ico dst (dst+1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have safe : safeBlock w body m := by
    copy_eval
    all_goals
      simp only [low 16 (by decide),low 17 (by decide),low 18 (by decide),
        low 19 (by decide),ite_false]
      assumption
  refine ⟨Steps.block _ safe,evalBlock_frame (by copy_eval),⟨?_,?_,?_⟩,?_,?_⟩ <;> copy_eval

private theorem keepCur {m : Memory} {src dst left : ℕ} (h : Cursor m src dst left) :
    Cursor (m.update ctl 1) src dst left := by
  have eq : ctl = 256 := rfl
  obtain ⟨src,dst,left⟩ := h
  exact ⟨by simp [Finsupp.update_apply, eq, src],by simp [Finsupp.update_apply, eq, dst],
    by simp [Finsupp.update_apply, eq, left]⟩

private theorem out_of_writes {dst len i : ℕ} (bank : 256 < i)
    (out : i < dst ∨ dst+len ≤ i) : i ∉ writes dst len := by
  simp [writes, bankWrites, Finset.mem_Ico]; omega

private theorem writes_mono {src dst n m : ℕ} (h₁ : src ≤ dst) (h₂ : dst+n ≤ src+m) :
    writes dst n ⊆ writes src m := by
  intro i
  simp [writes, bankWrites, Finset.mem_Ico]; omega

private theorem loop_path (w : Window) (xs : List ℤ) {m : Memory} {src dst : ℕ}
    (source : 257 < src) (dest : 257 < dst)
    (srcHi : src+xs.length ≤ w.hi) (dstHi : dst+xs.length ≤ w.hi)
    (nonclobber : dst ≤ src ∨ src+xs.length ≤ dst)
    (cur : Cursor m src dst xs.length) (one : m 19 = 1)
    (data : Stored m src xs) (width : ∀ z ∈ xs, bits z ≤ (w.env 0).width) :
    ∃ u, Steps w loop m u (8*xs.length+3) ∧ SameOutside (writes dst xs.length) m u ∧
      Stored u dst xs := by
  have ctlIn : ∀ d n, ctl ∈ writes d n := fun d n => Finset.mem_union_left _ (by decide)
  have ctlHi : ctl < w.hi := by change 256 < w.hi; omega
  induction xs generalizing m src dst
  all_goals
    have guardWidth : bits (m 18) ≤ (w.env 0).width := by
      rw [cur.remaining]
      exact address_word (by omega)
  case nil =>
    refine ⟨m.update ctl 1, Steps.whileDone (r := 18) ?_ ctlHi guardWidth,
      (SameOutside.refl _ _).update (ctlIn _ _) _, ?_⟩
    · change ¬0 < m 18
      rw [cur.remaining]; simp
    · intro i hi
      simp at hi
  case cons z zs ih =>
    have hdst : dst < w.hi := by simp at dstHi; omega
    have hleft : zs.length+1 ≤ w.hi := by simp at srcHi; omega
    have hw : bits z ≤ (w.env 0).width := width _ (by simp)
    have read : m src = z := by
      have h := data 0 (by simp)
      change m (src+0) = z at h
      simpa only [Nat.add_zero] using h
    obtain ⟨oneStep, same, next, one', hd⟩ :=
      body_path source dest (by (simp at srcHi; omega)) hdst hleft cur one read hw
    let v := evalBlock body m
    let nextMem := v.update ctl 1
    have nextOne : nextMem 19 = 1 := by
      have eq : ctl = 256 := rfl
      simpa [nextMem, Finsupp.update_apply, eq] using one'
    have tail : Stored nextMem (src+1) zs := by
      intro i hi
      have later : src+1+i ≠ dst := by simp at nonclobber; omega
      have out := out_of_writes (dst := dst) (len := 1) (i := src+1+i)
        (by omega) (by omega)
      have keep := (same.update (ctlIn _ _) 1) _ out
      have word := data (i+1) (by simpa using hi)
      change m (src+(i+1)) = zs[i] at word
      exact keep.trans (by simpa [Nat.add_assoc, Nat.add_comm i 1] using word)
    have order : dst+1 ≤ src+1 ∨ (src+1)+zs.length ≤ dst+1 := by
      simp at nonclobber
      omega
    obtain ⟨u, run, kept, wrote⟩ := ih (m := nextMem) (src := src+1) (dst := dst+1)
      (by omega) (by omega) (by simp at srcHi; omega) (by simp at dstHi; omega)
      order (keepCur next) nextOne tail (fun a ha => width _ (by simp [ha]))
    have cost : 1+5+2+(8*zs.length+3) = 8*(z::zs).length+3 := by simp; omega
    rw [← cost]
    refine ⟨u, Steps.whileMore (r := 18) ?_ ctlHi guardWidth oneStep run,
      ((same.update (ctlIn _ _) 1).mono (writes_mono le_rfl (by simp))).trans
        (kept.mono (writes_mono (by omega) (by simp; omega))), ?_⟩
    · change 0 < m 18
      rw [cur.remaining]; simp
    · intro i hi
      cases i with
      | zero =>
        have dst' : nextMem dst = z := by
          have neq : dst ≠ ctl := by change dst ≠ 256; omega
          simpa [nextMem, Finsupp.update_apply, neq] using hd
        exact (kept _ (out_of_writes (by omega) (Or.inl (by omega)))).trans dst'
      | succ i =>
        change u (dst+(i+1)) = zs[i]
        simpa [Nat.add_assoc, Nat.add_comm i 1] using wrote i (by simpa using hi)

theorem path {w : Window} {xs : List ℤ} {m : Memory} {src dst : ℕ}
    (source : 257 < src) (dest : 257 < dst)
    (srcHi : src+xs.length ≤ w.hi) (dstHi : dst+xs.length ≤ w.hi)
    (nonclobber : dst ≤ src ∨ src+xs.length ≤ dst)
    (cur : Cursor m src dst xs.length)
    (data : Stored m src xs) (width : ∀ z ∈ xs, bits z ≤ (w.env 0).width) :
    ∃ u, Steps w code m u (8*xs.length+4) ∧ SameOutside (writes dst xs.length) m u ∧
      Stored u dst xs := by
  have safe : safeOp w m ((Named.Op.const (19 : Fin 256) 1).lower bank 0) := by
    change (∀ i ∈ [19], i < w.hi) ∧ ∀ z ∈ [1], bits z ≤ _
    have one : bits 1 ≤ (w.env 0).width := address_word (w := w) (show 1 ≤ w.hi by omega)
    simp [one]; omega
  have init : Steps w (.atom (.const 19 1)) m (m.update 19 1) 1 :=
    Steps.atom _ (by intro d h; cases h) safe
  obtain ⟨rs,rd,rc⟩ := cur
  have start : Cursor (m.update 19 1) src dst xs.length :=
    ⟨by simp [Finsupp.update_apply,rs],by simp [Finsupp.update_apply,rd],by simp [Finsupp.update_apply,rc]⟩
  have read : Stored (m.update 19 1) src xs := by
    intro i hi
    have ne : src+i ≠ 19 := by omega
    simp [Finsupp.update_apply, ne, data i hi]
  obtain ⟨u,run,frame,write⟩ := loop_path w xs source dest srcHi dstHi nonclobber start
    (by simp) read width
  have touched : 19 ∈ writes dst xs.length := Finset.mem_union_left _ (by decide)
  refine ⟨_, ?_, ((SameOutside.refl _ _).update touched 1).trans frame, write⟩
  rw [show 8*xs.length+4 = 1+(8*xs.length+3) by omega]
  exact init.seq run

end LinftySVP.Layered.Main.Impl.Leaf.Copy
