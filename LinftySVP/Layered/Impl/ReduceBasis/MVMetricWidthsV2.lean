import LinftySVP.Layered.Impl.ReduceBasis.MVWidthCostV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideDotCharge

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel C5
open private Rational.raw_value Rational.Kind.raw from LinftySVP.Layered.Impl.ReduceBasis.Rational

theorem width_mono {x : ℚ} {A B : ℕ} (h : Rational.Width x A) (le : A≤B) : Rational.Width x B :=
  ⟨h.num.trans le,h.den.trans le⟩

theorem width_plus {x y : ℚ} {A B : ℕ} (hx : Rational.Width x A) (hy : Rational.Width y B) :
    Rational.Width (x+y) (A+B+1) := by
  have first := (Random.bits_mul_le x.num (y.den : ℤ)).trans (Nat.add_le_add hx.num hy.den)
  have second := (Random.bits_mul_le y.num (x.den : ℤ)).trans (Nat.add_le_add hy.num hx.den)
  have den := (Random.bits_mul_le (x.den : ℤ) (y.den : ℤ)).trans (Nat.add_le_add hx.den hy.den)
  have num := Random.bits_add_le _ _ first (show bits (y.num*(x.den : ℤ))≤A+B by omega)
  have cap := Implementation.FractionNormalize.canonical_width _ _ (by positivity : (0 : ℤ)<x.den*(y.den : ℤ))
    (A+B+1) num (by omega : bits ((x.den : ℤ)*y.den)≤_)
  have eq := Rational.raw_value .add x y
  change (((x.num*y.den+y.num*x.den : ℤ) : ℚ) / (((x.den : ℤ)*y.den : ℤ) : ℚ))=x+y at eq
  rw [eq] at cap
  exact ⟨cap.1,cap.2⟩

theorem width_times {x y : ℚ} {A B : ℕ} (hx : Rational.Width x A) (hy : Rational.Width y B) :
    Rational.Width (x*y) (A+B) := by
  have num := (Random.bits_mul_le x.num y.num).trans (Nat.add_le_add hx.num hy.num)
  have den := (Random.bits_mul_le (x.den : ℤ) (y.den : ℤ)).trans (Nat.add_le_add hx.den hy.den)
  have cap := Implementation.FractionNormalize.canonical_width _ _ (by positivity : (0 : ℤ)<x.den*(y.den : ℤ)) _ num den
  have eq := Rational.raw_value .mul x y
  change (((x.num*y.num : ℤ) : ℚ) / (((x.den : ℤ)*y.den : ℤ) : ℚ))=x*y at eq
  rw [eq] at cap
  exact ⟨cap.1,cap.2⟩

theorem width_sum {n W} (f : Fin n → ℚ) (bounded : ∀ i, Rational.Width (f i) W)
    (j : ℕ) (within : j≤n) : Rational.Width (qsum f j) (1+j*(W+1)) := by
  induction j with
  | zero => simp only [qsum_zero,Nat.zero_mul,Nat.add_zero]; exact ⟨by decide,by decide⟩
  | succ j ih =>
    let i : Fin n := ⟨j,by omega⟩
    rw [show qsum f (j+1)=qsum f j+f i from qsum_next f i]
    refine width_mono (width_plus (ih (by omega)) (bounded i)) ?_
    rw [Nat.succ_mul]; omega

def rowWidth (d W : ℕ) := 1+d*(2*W+1)
def residualWidth (d W : ℕ) := W+rowWidth d W+1
def scoreWidth (m d W : ℕ) := 1+m*(2*residualWidth d W+1)

theorem coeff_word {d W} (z : Coeff d) (i : Fin d) (hz : zwidth z≤W) : Rational.Width (z i : ℚ) W := by
  have pos : 1≤zwidth z := by unfold zwidth; omega
  exact ⟨by simpa [bits,FasterSVP.RAM.bits] using (SlideMemory.digit_le_width z i).trans hz,by
    simp only [Rat.den_intCast]
    exact (show bits ((1 : ℕ) : ℤ)=1 from rfl) ▸ pos.trans hz⟩

theorem point_word {m W} (t : Point m) (i : Fin m) (ht : pwidth t≤W) : Rational.Width (t i) W := by
  have cell := Finset.single_le_sum (s := Finset.univ) (f := fun j : Fin m => (t j).num.natAbs.size+(t j).den.size+1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold pwidth at ht
  exact ⟨by change (t i).num.natAbs.size ≤ W; omega,by change (t i).den.size ≤ W; omega⟩

theorem row_prefix_width {m d W} (B : Mat m d) (z : Coeff d) (i : Fin m) (k : ℕ) (within : k≤d)
    (wb : width B≤W) (wz : zwidth z≤W) :
    Rational.Width (qsum (fun j => B i j*(z j : ℚ)) k) (rowWidth d W) := by
  have digs (j : Fin d) := width_times (SlideArrayCost.widthAt B i j wb) (coeff_word z j wz)
  apply width_mono (width_sum _ digs k within)
  change 1+k*(W+W+1)≤1+d*(2*W+1)
  rw [two_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ within) 1

theorem position_width {m d W} (B : Mat m d) (z : Coeff d) (i : Fin m) (wb : width B≤W) (wz : zwidth z≤W) :
    Rational.Width (position B z i) (rowWidth d W) := by
  simpa only [qsum_full,position,Matrix.mulVec,dotProduct] using row_prefix_width B z i d le_rfl wb wz

theorem residual_word {m d W} (B : Mat m d) (z : Coeff d) (t : Point m) (i : Fin m)
    (wb : width B≤W) (wz : zwidth z≤W) (wt : pwidth t≤W) :
    Rational.Width (t i+position B z i) (residualWidth d W) :=
  width_plus (point_word t i wt) (position_width B z i wb wz)

theorem score_prefix_width {m d W} (B : Mat m d) (z : Coeff d) (t : Point m) (k : ℕ) (within : k ≤ m)
    (wb : width B≤W) (wz : zwidth z≤W) (wt : pwidth t≤W) :
    Rational.Width (qsum (fun i => (t i+position B z i)^2) k) (scoreWidth m d W) := by
  have each (i : Fin m) : Rational.Width ((t i+position B z i)^2) (2*residualWidth d W) := by
    rw [pow_two,two_mul]
    exact width_times (residual_word B z t i wb wz wt) (residual_word B z t i wb wz wt)
  exact width_mono (width_sum _ each k within) (Nat.add_le_add_left (Nat.mul_le_mul_right _ within) 1)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
