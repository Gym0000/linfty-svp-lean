import LinftySVP.Layered.Impl.Merge.KeyRows
import LinftySVP.Layered.Impl.Merge.Signed

/-! Signed cross-products shared by the half-open test and the output write.
The sums and differences use the common positive denominator in register 105. -/
namespace LinftySVP.Layered.Main.Impl.Merge.Coordinates
open Algorithm Structured Kit Model
open Machine (Reg)

structure Width (x : ℚ) (B : ℕ) : Prop where
  num : bits x.num ≤ B
  den : x.den.size ≤ B

def minus (x y : ℚ) : ℤ := x.num*y.den-y.num*x.den
def plus (x y : ℚ) : ℤ := x.num*y.den+y.num*x.den
def common (x y : ℚ) := x.den*y.den

theorem common_pos (x y : ℚ) : 0 < common x y := Nat.mul_pos x.den_pos y.den_pos

theorem fractions (x y : ℚ) :
    (minus x y : ℚ)/(common x y : ℚ) = x-y ∧ (plus x y : ℚ)/(common x y : ℚ) = x+y := by
  simp only [minus,plus,common,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,
    Nat.cast_mul,← (Rat.mul_den_eq_num x),← (Rat.mul_den_eq_num y)]
  constructor <;> field_simp <;> ring

theorem bounds (x y : ℚ) {B : ℕ} (hx : Width x B) (hy : Width y B) :
    bits (minus x y) ≤ 2*B+1 ∧ bits (plus x y) ≤ 2*B+1 ∧ (common x y).size ≤ 2*B := by
  have a := Random.bits_mul_le x.num (y.den : ℤ)
  have b := Random.bits_mul_le y.num (x.den : ℤ)
  have c := Random.bits_mul_le (x.den : ℤ) (y.den : ℤ)
  have dx : bits (x.den : ℤ) ≤ B := hx.den
  have dy : bits (y.den : ℤ) ≤ B := hy.den
  have u : bits (x.num*y.den) ≤ 2*B := by have := hx.num; omega
  have v : bits (y.num*x.den) ≤ 2*B := by have := hy.num; omega
  refine ⟨Random.bits_sub_le _ _ u v,Random.bits_add_le _ _ u v,?_⟩
  change bits ((x.den*y.den : ℕ) : ℤ) ≤ _
  rw [Nat.cast_mul]; omega

def cells : Finset ℕ := {100,101,102,103,104,105,120,121}

private def words (x y : ℚ) (p q : ℕ) : List Signed.Line :=
  [.load 100 120 p x.num,.load 101 121 q y.num,.add 120 120 13 p 1,.add 121 121 13 q 1,
   .load 102 120 (p+1) x.den,.load 105 121 (q+1) y.den,.add 120 120 13 (p+1 : ℕ) 1,.add 121 121 13 (q+1 : ℕ) 1,
   .mul 100 100 105 x.num y.den,.mul 101 101 102 y.num x.den,
   .sub 103 100 101 (x.num*y.den) (y.num*x.den),.add 104 100 101 (x.num*y.den) (y.num*x.den),
   .mul 105 102 105 x.den y.den]

local macro "coord_trace" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [words,Signed.valid,Signed.replay,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,
     Refines.Arithmetic.eval,Finsupp.update_apply,cells,minus,plus,common, *] <;>
  (repeat' apply And.intro) <;> first | trivial | rfl | omega | ((repeat' split) <;> first | omega | assumption) | skip)

theorem run {w : Window} {m : Memory} (x y : ℚ) (p q B : ℕ)
    (left : Key.Cell m p x) (right : Key.Cell m q y) (xp : m 120 = p) (yp : m 121 = q)
    (one : m 13 = 1) (hp : 256 < p) (hq : 256 < q) (pr : p+2 ≤ w.hi) (qr : q+2 ≤ w.hi)
    (hx : Width x B) (hy : Width y B) (wide : 2*B+1 ≤ (w.env 0).width) :
    let z := evalBlock Machine.coordinate m
    Steps w (block Machine.coordinate) m z 13 ∧ SameOutside cells m z ∧
      z 120 = (p+2 : ℕ) ∧ z 121 = (q+2 : ℕ) ∧ z 103 = minus x y ∧
      z 104 = plus x y ∧ z 105 = (common x y : ℕ) := by
  obtain ⟨xn,xd⟩ := left
  obtain ⟨yn,yd⟩ := right
  obtain ⟨bx,dx⟩ := hx
  obtain ⟨by',dy⟩ := hy
  have wx : addressBits x.den ≤ B := dx
  have wy : addressBits y.den ≤ B := dy
  have mx := Random.bits_mul_le x.num (y.den : ℤ)
  have my := Random.bits_mul_le y.num (x.den : ℤ)
  have xx : bits (x.den : ℤ) ≤ B := dx
  have yy : bits (y.den : ℤ) ≤ B := dy
  have bw : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have wp : addressBits p ≤ _ := Rank.address_word w (show p ≤ w.hi by omega)
  have wq : addressBits q ≤ _ := Rank.address_word w (show q ≤ w.hi by omega)
  have wp' : bits ((p:ℤ)+1) ≤ (w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using Rank.address_word w (show p+1 ≤ w.hi by omega)
  have wq' : bits ((q:ℤ)+1) ≤ (w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using Rank.address_word w (show q+1 ≤ w.hi by omega)
  have ap : ((p:ℤ)+1).toNat = p+1 := by omega
  have aq : ((q:ℤ)+1).toNat = q+1 := by omega
  have check : Signed.valid w cells (words x y p q) m := by coord_trace
  obtain ⟨safe,written,eqn⟩ := Signed.trace (by omega) check
  change evalBlock Machine.coordinate m = _ at eqn
  exact ⟨Steps.block _ safe,evalBlock_frame written,by rw [eqn]; coord_trace⟩

def Inside (r : Key.Radius) (x : ℤ) (D : ℕ) : Prop :=
  -(r.num : ℤ)*D ≤ x*r.den ∧ x*r.den < (r.num : ℤ)*D
instance (r : Key.Radius) (x : ℤ) (D : ℕ) : Decidable (Inside r x D) := inferInstanceAs (Decidable (_ ∧ _))

theorem inside_iff (r : Key.Radius) (x : ℤ) (D : ℕ) (pos : 0 < D) :
    Inside r x D ↔ -r.value ≤ (x : ℚ)/D ∧ (x : ℚ)/D < r.value := by
  have dp : (0:ℚ) < D := by exact_mod_cast pos
  have rp : (0:ℚ) < r.den := by exact_mod_cast r.positive
  rw [Inside,Key.Radius.value,← neg_div,div_le_div_iff₀ rp dp,div_lt_div_iff₀ dp rp]
  norm_cast

theorem eligible_iff {n} (s r : Key.Radius) (x y : Vec n) : eligible s.value r.value x y ↔
    ∀ i, Inside r (minus (x i) (y i)) (common (x i) (y i)) ∧
      Inside s (plus (x i) (y i)) (common (x i) (y i)) := by
  simp only [eligible,mem_cube,mem_midpointCube,Pi.sub_apply]
  simp_rw [inside_iff _ _ _ (common_pos ..)]
  simp only [(fractions _ _).1,(fractions _ _).2]
  constructor
  · rintro ⟨hx,hy⟩ i
    exact ⟨hx i,by obtain ⟨low,hi⟩ := hy i; exact ⟨by linarith,by linarith⟩⟩
  · intro h
    refine ⟨fun i => (h i).1,fun i => ?_⟩
    obtain ⟨lo,hi⟩ := (h i).2
    exact ⟨by linarith,by linarith⟩

end LinftySVP.Layered.Main.Impl.Merge.Coordinates
