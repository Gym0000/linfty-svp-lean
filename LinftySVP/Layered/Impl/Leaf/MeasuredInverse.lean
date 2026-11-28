import LinftySVP.Layered.Impl.Leaf.Initialization
import LinftySVP.Layered.Impl.Leaf.MeasuredInput

/-! Use the actual reduced-basis width to bound the inverse pass in the
same fixed text. The determinant envelope still protects every RAM operand. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.MeasuredInverse

open Algorithm Structured Model Kit ReduceBasis Prime.Prepare
open InverseRoot (WorkspaceAt setupBound setup)
open private InverseBounds.raw_words from LinftySVP.Layered.Impl.Leaf.InverseBounds
open private Initialization.setup_packet from LinftySVP.Layered.Impl.Leaf.Initialization

def wordBudget (a : Input) := min (payloadBits a) (MeasuredInput.amount a)
def entryBits (n T : ℕ) := T+(1+n*(1+n*T))
def determinantBits (n T : ℕ) := n*n+n*entryBits n T+1

private theorem matrix {a : Input} {d : GridData a.n} {c : Vec a.n} {r : Reduction}
    (node : NodeAt r a d 0 c) (rSpec : ReductionSpec r) (words : (Request.leaf d c : Request a .leaf).widthOK) :
    ∀ i j, Rational.Width (d.gamma.basis i j) (wordBudget a) := by
  intro i j
  have a := InverseBounds.raw_words words i j
  have b := MeasuredInput.basis rSpec node i j
  exact ⟨le_min a.num b.num,le_min a.den b.den⟩

private theorem narrowed {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n} {r : Reduction}
    (node : NodeAt r a d 0 c) (rSpec : ReductionSpec r) (words : (Request.leaf d c : Request a .leaf).widthOK)
    (fit : stdWidth a ≤ w.width) :
    InversePass.WordBudget w d.gamma.basis (2^InverseBounds.entryBits a) (determinantBits a.n (wordBudget a)) := by
  let n := a.n
  let T := wordBudget a
  let B := determinantBits n T
  let A := d.gamma.basis
  have raw := matrix node rSpec words
  have hw := (InverseBounds.ready words fit).1
  have le : entryBits n T ≤ InverseBounds.entryBits a := by
    have h : T ≤ payloadBits a := min_le_left ..
    unfold entryBits InverseBounds.entryBits
    gcongr
  have mono : B ≤ InverseBounds.determinantBits a := by
    unfold B determinantBits InverseBounds.determinantBits
    gcongr
  have den := Inverse.denominator_width A raw
  have e : entryBits n T ≤ B := by
    have p : entryBits n T ≤ n*entryBits n T := Nat.le_mul_of_pos_left (entryBits n T) a.valid.1
    unfold B determinantBits
    omega
  have entry := Inverse.cleared_width A raw
  have modified (i j r t : Fin n) : bits (Inverse.replaced A i j r t) ≤ entryBits n T := by
    unfold Inverse.replaced
    by_cases h : r = j
    · subst r
      rw [Matrix.updateRow_self]
      simp only [Pi.single_apply]
      split
      · change 1 ≤ _
        unfold entryBits; omega
      · exact Nat.zero_le _
    · rw [Matrix.updateRow_ne h]
      exact entry r t
  refine ⟨hw.unit,hw.source,hw.magnitude,hw.envelope,?_,Inverse.determinant_width _ entry,
    fun i j => Inverse.determinant_width _ (modified i j),?_⟩
  · exact den.trans ((show 1+n*(1+n*T) ≤ entryBits n T by unfold entryBits; omega).trans e)
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 mono) 1).trans hw.limit

def fuel (a : Input) (d : GridData a.n) :=
  25+setupBound a.n d.gamma.basis+
    a.n*a.n*(InverseTable.cellBound a.n (determinantBits a.n (wordBudget a))+3)

theorem path {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n} {m : Memory} {r : Reduction}
    (node : NodeAt r a d 0 c) (rSpec : ReductionSpec r)
    (p : PacketData w (Request.leaf d c : Request a .leaf).payload m)
    (fit : sized w a 5 (Request.leaf d c : Request a .leaf).payload)
    (word : (Request.leaf d c : Request a .leaf).widthOK) :
    let x := WorkspaceAt w (.leaf d c) fit
    ∃ u k, Steps w InverseRoot.code m u k ∧ k ≤ fuel a d ∧
      SameOutside (footprint w) m u ∧
      (∀ i j : Fin a.n, Rational.Pair u (x.atIndex i j) (rationalInverse d.gamma.basis i j)) ∧
      PacketData w (Request.leaf d c : Request a .leaf).payload u := by
  let x := WorkspaceAt w (.leaf d c) fit
  obtain ⟨v,first,vf,entered⟩ := start_path p fit word
  have low := w.above
  have top := p.room
  rw [Wire.size] at top
  have endWire : Wire.node w a.n ≤ w.hi := by
    unfold Wire.node Wire.meshPtr Wire.scale Wire.basis
    omega
  obtain ⟨addressed,af,heads⟩ := Wire.addresses_path entered.packet.base entered.dimension endWire
  have wp := InputScalars.packet_keep entered.packet (af.mono (by decide))
  have wn := (af 27 (by decide)).trans entered.dimension
  have sp := (af 25 (by decide)).trans entered.spill
  obtain ⟨s,i,prepared,ib,sf,data,packet⟩ := Initialization.setup_packet wp fit wn heads.basis sp word
  obtain ⟨u,j,did,jb,keep,out,bank⟩ := InverseBank.table x data (narrowed node rSpec word fit.2) a.valid.1
  have ha : Wire.writes ⊆ footprint w :=
    (by decide : Wire.writes ⊆ Finset.range 258).trans Finset.subset_union_left
  have own : InverseTable.writes x 0 ⊆ footprint w := by
    intro i h
    simp only [InverseTable.writes,cellRange,Finset.mem_union,Finset.mem_Ico] at h
    have base : x.spill = w.ptr+(Request.leaf d c : Request a .leaf).payload.length+1 := rfl
    have low := x.outputLow
    have top := x.outputEnd
    rcases h with h|h|h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  refine ⟨u,10+(10+(i+j)),first.seq (addressed.seq (prepared.seq did)),by unfold fuel; omega,
    ((vf.trans (af.mono ha)).trans sf).trans (keep.mono own),out,?_⟩
  apply Control.keep_packet packet bank
  intro r lo hi
  apply keep
  have rb := w.above
  have out := x.outputLow
  have endPacket : r < x.spill := hi
  simp [InverseTable.writes,cellRange,Finset.mem_Ico]
  omega

private theorem size_bound {n T : ℕ} {A : RationalBasis n}
    (width : ∀ i j, Rational.Width (A i j) T) :
    scanCost (entries A) ≤ n*n*(4*T+3) := by
  have row (q : ℚ) (hq : q ∈ entries A) : pairCost q ≤ 4*T+3 := by
    obtain ⟨xs,hs,hq⟩ := List.mem_flatten.mp hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
    have x := (width i j).num
    have y := (width i j).den
    change (A i j).num.natAbs.size ≤ T at x
    change (A i j).den.size ≤ T at y
    unfold pairCost
    omega
  have h (xs : List ℚ) : (∀ q ∈ xs, pairCost q ≤ 4*T+3) →
      (xs.map pairCost).sum ≤ xs.length*(4*T+3) := by
    induction xs with
    | nil => simp
    | cons q qs ih =>
      intro all
      have left := all q (by simp)
      have rest := ih (fun r hr => all r (by simp [hr]))
      simp only [List.map_cons,List.length_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
      omega
  unfold scanCost
  simpa only [entries_length] using h _ row

theorem scan_fee {a : Input} {d : GridData a.n} {c : Vec a.n} {r : Reduction}
    (node : NodeAt r a d 0 c) (spec : ReductionSpec r)
    (words : (Request.leaf d c : Request a .leaf).widthOK) :
    scanCost (entries d.gamma.basis) ≤ a.n*a.n*(4*wordBudget a+3) :=
  size_bound (matrix node spec words)

private theorem power_product (X K L A : ℕ) : X^K*(A*X^L) = A*X^(K+L) := by
  rw [pow_add]
  ac_rfl

private theorem power_succ_mul (X A L : ℕ) : X*(A*X^L) = A*X^(L+1) := by
  rw [pow_succ]
  ac_rfl

private theorem cell_fee (n X T : ℕ) (pos : 1 ≤ X) (dim : n ≤ X) (word : T ≤ 10^28*X^94) :
    InverseTable.cellBound n (determinantBits n T)+3 ≤ 10^32*X^97 := by
  have inc : ∀ a b : ℕ, a ≤ b → X^a ≤ X^b :=
    fun a b h => Nat.pow_le_pow_right (by omega) h
  have one := Nat.one_le_pow 97 X pos
  have small : n ≤ X^97 := dim.trans (Nat.le_self_pow (by decide) _)
  have sq : n*n ≤ X^2 := by rw [pow_two]; exact Nat.mul_le_mul dim dim
  have f₁ := Nat.mul_le_mul dim word
  rw [power_succ_mul] at f₁
  change _ ≤ 10^28*X^95 at f₁
  have f₂ := Nat.mul_le_mul dim (Nat.add_le_add_left f₁ 1)
  conv at f₂ => rhs; rw [Nat.mul_add,Nat.mul_one,power_succ_mul]
  change _ ≤ X+10^28*X^96 at f₂
  have X96 := Nat.le_self_pow (by decide : 96 ≠ 0) X
  have X94 := inc 94 96 (by decide)
  have one96 := Nat.one_le_pow 96 X pos
  have e : entryBits n T ≤ 3*10^28*X^96 := by
    unfold entryBits
    norm_num1 at *
    omega
  have f₃ := Nat.mul_le_mul dim e
  rw [power_succ_mul] at f₃
  change _ ≤ 3*10^28*X^97 at f₃
  have de : determinantBits n T ≤ 4*10^28*X^97 := by
    unfold determinantBits
    have s := sq.trans (inc 2 97 (by decide))
    norm_num1 at *
    omega
  have row : Prime.Prepare.Bird.rowMax n+3 ≤ 50*X^2 := by
    have h := Nat.mul_le_mul dim (show 19*n+20 ≤ 39*X by omega)
    rw [show X*(39*X) = 39*X^2 by ring] at h
    have f := Nat.one_le_pow 2 X pos
    unfold Prime.Prepare.Bird.rowMax
    omega
  have tmp := Nat.mul_le_mul dim row
  rw [power_succ_mul] at tmp
  change _ ≤ 50*X^3 at tmp
  have pass : Prime.Prepare.Bird.passMax n+3 ≤ 70*X^3 := by
    have f := Nat.one_le_pow 3 X pos
    unfold Prime.Prepare.Bird.passMax
    omega
  have r := Nat.mul_le_mul (show n-1 ≤ X by omega) pass
  rw [power_succ_mul] at r
  change _ ≤ 70*X^4 at r
  have X2 := inc 2 97 (by decide)
  have X4 := inc 4 97 (by decide)
  unfold InverseTable.cellBound
  norm_num1 at *
  omega

theorem fee {a : Input} {d : GridData a.n} {c : Vec a.n} {r : Reduction}
    (node : NodeAt r a d 0 c) (spec : ReductionSpec r)
    (words : (Request.leaf d c : Request a .leaf).widthOK) :
    16*fuel a d ≤ overhead a.n a.S := by
  let X := a.X
  let n := a.n
  let T := wordBudget a
  have pos : 1 ≤ X := a.positive
  have dim : n ≤ X := by unfold n X Input.X; omega
  have tw : T ≤ 10^28*X^94 := (min_le_right ..).trans (MeasuredInput.bound a)
  have two : n*n ≤ X^2 := by rw [pow_two]; exact Nat.mul_le_mul dim dim
  have cells := Nat.mul_le_mul two (cell_fee n X T pos dim tw)
  rw [power_product] at cells
  change _ ≤ 10^32*X^99 at cells
  have scan := scan_fee node spec words
  have small : 4*T+3 ≤ 10^29*X^94 := by
    have one := Nat.one_le_pow 94 X pos
    norm_num1 at tw ⊢
    omega
  have wide := scan.trans (Nat.mul_le_mul two small)
  rw [power_product] at wide
  change _ ≤ 10^29*X^96 at wide
  have other : (n-1)*(Prime.Prepare.Bird.passMax n+3) ≤ 10^32*X^97 := by
    have t := cell_fee n X 0 pos dim (Nat.zero_le _)
    unfold InverseTable.cellBound at t
    omega
  have iter (k : ℕ) (h : k ≤ 128) : X^k ≤ X^128 := Nat.pow_le_pow_right pos h
  have one := Nat.one_le_pow 128 X pos
  have X2 := iter 2 (by decide)
  have X96 := iter 96 (by decide)
  have X97 := iter 97 (by decide)
  have X99 := iter 99 (by decide)
  change 16*(25+setupBound n d.gamma.basis+
    n*n*(InverseTable.cellBound n (determinantBits n T)+3)) ≤ 10^60*X^128
  unfold setupBound
  norm_num1 at *
  omega

end LinftySVP.Layered.Main.Impl.Leaf.MeasuredInverse
