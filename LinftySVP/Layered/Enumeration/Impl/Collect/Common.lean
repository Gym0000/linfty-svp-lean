import LinftySVP.Layered.Enumeration.Impl.Collect.Code
import LinftySVP.Layered.Impl.ReduceBasis.ArrayFrame

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit
open Main.Impl.Leaf.Copy (Stored)

def Path (w : Window) (d : Finset ℕ) (t : Text) (m : Memory) (bound : ℕ)
    (post : Memory → Prop) : Prop :=
  ∃ u k, Steps w t m u k ∧ k ≤ bound ∧ SameOutside d m u ∧ post u

theorem Path.block {w d ops m bound post} (safe : safeBlock w ops m)
    (writes : writesIn d ops m) (paid : ops.length ≤ bound) (out : post (evalBlock ops m)) :
    Path w d (Layered.block ops) m bound post :=
  ⟨_, _, Steps.block _ safe, paid, evalBlock_frame writes, out⟩

theorem regAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
theorem control_eq : ctl = 256 := rfl

theorem addressWord (w : Window) {n : ℕ} (h : n ≤ w.hi) :
    bits (n : ℤ) ≤ (w.env 0).width :=
  (cast_bits_le h).trans (by simp only [Window.env, Nat.max_zero]; omega)

theorem intAddressWord (w : Window) {z : ℤ} (lo : 0 ≤ z) (hi : z ≤ w.hi) :
    bits z ≤ (w.env 0).width :=
  (Int.toNat_of_nonneg lo).symm ▸ addressWord w (by omega)

macro "collect_eval" "[" args:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false})
    [evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,regAddr,Op.instruction,Op.writeAddress,
      Op.eval,memoryAddresses,operands,Finsupp.update_apply,Int.toNat_natCast,Finset.mem_Ico,
      Finset.mem_range,control_eq,$args,*] <;>
  (repeat' first | apply And.intro | exact True.intro) <;>
  first | assumption | omega | (apply addressWord; omega) | (apply intAddressWord <;> omega) | (apply intAddressWord <;> push_cast <;> omega) | skip)

theorem bits_of_natAbs {w : Window} {z : ℤ} {E : ℕ}
    (h : z.natAbs ≤ 2^E) (cap : E+1 ≤ (w.env 0).width) : bits z ≤ (w.env 0).width :=
  ((Nat.size_le_size h).trans_eq Nat.size_pow).trans cap

theorem globalHi (p : Prices) (a : Input) {w : Window} (h : w.hi ≤ (rootWindow a).hi) :
    w.hi ≤ (p.window a).hi := h.trans (Image.windowBounds p a).1

theorem coordinateWidth (p : Prices) (a : Input) :
    p.coordinate.atInput a ≤ ((p.window a).env 0).width := by
  have := (Nat.le_add_right (p.coordinate.atInput a) 2).trans (Nat.le_mul_of_pos_left _ a.valid.1)
  simp only [Window.env, Prices.window, Prices.keyWidth] at *
  omega

theorem payload_width (p : Prices) (a : Input) :
    8*payloadBits a + 4*a.n + 16 ≤ ((p.window a).env 0).width := by
  have h := Nat.le_self_pow (n := 6) (by decide) (a.n + a.S + payloadBits a + 2)
  have hw : stdWidth a ≤ ((p.window a).env 0).width := by simp only [Window.env, Prices.window]; omega
  unfold stdWidth at hw
  omega

theorem vectorLength {n : ℕ} (v : Vec n) : (wordsV v).length = 2*n := by
  simp [wordsV, wordsQ, List.length_flatten, List.map_ofFn, Function.comp_def, Nat.mul_comm]

theorem basisLength {n : ℕ} (B : RationalBasis n) : (wordsB B).length = 1+2*(n*n) := by
  simp [wordsB,List.length_flatten,List.map_ofFn,Function.comp_def,vectorLength]; ring

theorem stored_left {m : Memory} {b : ℕ} {xs ys : List ℤ} (h : Stored m b (xs++ys)) :
    Stored m b xs := fun i hi =>
  (h i (by simp; omega)).trans (List.getElem_append_left hi)

theorem stored_right {m : Memory} {b : ℕ} {xs ys : List ℤ} (h : Stored m b (xs++ys)) :
    Stored m (b+xs.length) ys := fun i hi => by
  have hx := (h (xs.length+i) (by simp; omega)).trans (List.getElem_append_right (Nat.le_add_right xs.length i))
  simpa only [Nat.add_assoc,Nat.add_sub_cancel_left] using hx

theorem stored_append {m : Memory} {b : ℕ} {xs ys : List ℤ} (l : Stored m b xs)
    (r : Stored m (b+xs.length) ys) : Stored m b (xs++ys) := fun i hi => by
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]; exact l i h
  · rw [List.getElem_append_right (by omega)]
    simpa [Nat.add_assoc, Nat.add_sub_of_le (show xs.length ≤ i by omega)] using
      r (i-xs.length) (by simp at hi; omega)

theorem stored_stable {m u : Memory} {base : ℕ} {xs : List ℤ} {d : Finset ℕ}
    (h : Stored m base xs) (same : SameOutside d m u)
    (outside : ∀ i < xs.length, base+i ∉ d) : Stored u base xs :=
  fun i hi => (same _ (outside i hi)).trans (h i hi)

theorem sep_domain {P Q : HProp} {D E : Finset ℕ}
    (p : ∀ h, P h → HasDomain h D) (q : ∀ h, Q h → HasDomain h E)
    {h : Heap} (hh : (P ∗ Q) h) : HasDomain h (D ∪ E) := by
  obtain ⟨l,r,hl,hr,_,eq⟩ := hh
  intro i
  rw [Finset.mem_union,← p l hl i,← q r hr i,eq]
  cases x : l i <;> cases y : r i <;> simp [x,y]

theorem packetCell {w : Window} {i : ℕ} (lo : w.ptr ≤ i) (hi : i < w.hi) :
    i ∈ footprint w := Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨lo,hi⟩)

theorem bankSubset (w : Window) : Finset.range 258 ⊆ footprint w := Finset.subset_union_left

theorem logDisjoint {p : Prices} {a : Input} {w : Window}
    (hi : w.hi ≤ (rootWindow a).hi) : Disjoint (footprint w) (p.logCells a) := by
  have start : (rootWindow a).hi ≤ p.logBase a := Nat.le_add_right _ _
  have high : 258 ≤ (rootWindow a).hi := by change 258 ≤ cap _ _; unfold cap; omega
  refine Finset.disjoint_left.mpr fun i hw hl => ?_
  simp only [footprint,Prices.logCells,Finset.mem_union,Finset.mem_range,Finset.mem_Ico] at hw hl
  omega

theorem not_mem_of_sub_range {S : Finset ℕ} {n i : ℕ} (sub : S ⊆ Finset.range n) (h : n ≤ i) :
    i ∉ S := fun hi => absurd (Finset.mem_range.mp (sub hi)) (by omega)

end LinftySVP.Layered.Enumeration.Impl.Collect
