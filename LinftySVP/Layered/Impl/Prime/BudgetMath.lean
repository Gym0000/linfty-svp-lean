import LinftySVP.Layered.Impl.Prime.SearchBounds
import LinftySVP.Layered.Impl.Prime.Intensity

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare.Budget
open Algorithm Structured Model Kit
namespace Th
export Implementation.ClosureThreshold (calls calls_pos calls_width width attempts_eq attempts_width)
end Th

def scale (S : ℕ) := (S+1)^7
def scales (S : ℕ) := scale S*10000
def multiplier (n S : ℕ) := scales S*(Q n+1)
def xPower (n S : ℕ) := (n+S+1)^128
def priced (n S : ℕ) := xPower n S*10^60
def weighted (n S : ℕ) := priced n S*3^n
def work (n S : ℕ) := weighted n S*2^(8*h n)
def extra (n : ℕ) := (3*N n)*(n+1)
def tail (n S : ℕ) := work n S+extra n+(n+1)

private theorem reorder (u v r t : ℕ) : u*v*r*t = r*t*(v*u) := by ac_rfl

theorem calls_eq (n S : ℕ) : multiplier n S*tail n S = Th.calls n S := by
  have scaleEq : scales S = Implementation.ClosureThreshold.scaleAllowance S := Nat.mul_comm _ _
  have workEq : work n S = Implementation.ClosureThreshold.Wmax n S := by
    rw [Implementation.ClosureThreshold.Wmax_eq]
    exact reorder ((n+S+1)^128) (10^60) (3^n) (2^(8*h n))
  unfold multiplier tail Th.calls
  simp only [scaleEq,workEq,extra,Nat.add_assoc]

/-- All nonnegative intermediates on the call-cap side fit the already
proved call-count width. The final additions after clog are bounded by attempts. -/
def values (n S : ℕ) := [0,1,2,3,7,8,20,128,10000,10^60,n,S,n+S,n+S+1,S+1,scale S,
  scales S,Q n,Q n+1,multiplier n S,xPower n S,priced n S,3^n,weighted n S,h n,8*h n,2^(8*h n),
  work n S,N n,3*N n,n+1,extra n,work n S+extra n,tail n S,Th.calls n S]

private theorem factors_le {a b : ℕ} (pa : 0 < a) (pb : 0 < b) : a ≤ a*b ∧ b ≤ a*b :=
  ⟨Nat.le_mul_of_pos_right a pb,Nat.le_mul_of_pos_left b pa⟩

private theorem values_le (n S : ℕ) : ∀ v ∈ values n S, v ≤ Th.calls n S := by
  have posS : 0 < scale S := by unfold scale; positivity
  have sc := factors_le posS (by decide : 0 < 10000); change scale S ≤ scales S ∧ 10000 ≤ scales S at sc
  have fr := factors_le (a := scales S) (b := Q n+1) (by omega) (by omega)
  change scales S ≤ multiplier n S ∧ Q n+1 ≤ multiplier n S at fr
  have xp : 0 < xPower n S := by dsimp [xPower]; positivity
  have c := factors_le xp (by norm_num : 0 < 10^60)
  change xPower n S ≤ priced n S ∧ 10^60 ≤ priced n S at c
  have w := factors_le (a := priced n S) (b := 3^n) (by omega) (by positivity)
  change priced n S ≤ weighted n S ∧ 3^n ≤ weighted n S at w
  have two := factors_le (a := weighted n S) (b := 2^(8*h n)) (by omega) (by positivity)
  change weighted n S ≤ work n S ∧ 2^(8*h n) ≤ work n S at two
  have hle := (Nat.lt_two_pow_self (n := 8*h n))
  have extraP := factors_le (a := 3*N n) (b := n+1) (Nat.mul_pos (by decide) (N_pos n)) (by omega)
  change 3*N n ≤ extra n ∧ n+1 ≤ extra n at extraP
  have ts : work n S+extra n+(n+1) = tail n S := rfl
  have call := factors_le (a := multiplier n S) (b := tail n S) (by omega) (by omega)
  rw [calls_eq] at call
  have Ssmall : S+1 ≤ scale S := Nat.le_self_pow (by decide) _
  have Xsmall : n+S+1 ≤ xPower n S := Nat.le_self_pow (by decide) _
  intro v hv
  simp only [values,List.mem_cons,List.mem_nil_iff,or_false] at hv
  rcases hv with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst v <;> omega

theorem word {w : Window} (a : Input) (fit : stdWidth a ≤ w.width) {v : ℕ} (mem : v ∈ values a.n a.S) :
    bits (v:ℤ) ≤ (w.env 0).width := by
  have cw := Implementation.ClosureThreshold.calls_width a.n a.S
  have bound : Th.width a.n a.S ≤ payloadBits a := by unfold payloadBits bootstrapBits; omega
  exact (cast_bits_le (values_le a.n a.S v mem)).trans
    (cw.trans (bound.trans ((payload_fits_word a).trans (fit.trans (by simp [Window.env]; omega)))))

structure Registers (n S Y : ℕ) (m : Memory) : Prop where
  zero : m 5 = 0
  one : m 3 = 1
  two : m 4 = 2
  dim : m 6 = n
  size : m 7 = S
  precision : m 8 = h n
  endpoint : m 10 = Y
  nodes : m 80 = Q n
  threePow : m 83 = (3^n : ℕ)
  intensity : m 85 = N n

def cells : Finset ℕ := powerCells ∪ {11,12,32,38,39,81,82,84,86,256}

theorem Registers.keep {n S Y m u} (h : Registers n S Y m) (fr : SameOutside cells m u) : Registers n S Y u :=
  ⟨(fr _ (by decide)).trans h.zero,(fr _ (by decide)).trans h.one,(fr _ (by decide)).trans h.two,
    (fr _ (by decide)).trans h.dim,(fr _ (by decide)).trans h.size,(fr _ (by decide)).trans h.precision,
    (fr _ (by decide)).trans h.endpoint,(fr _ (by decide)).trans h.nodes,(fr _ (by decide)).trans h.threePow,
    (fr _ (by decide)).trans h.intensity⟩

end LinftySVP.Layered.Main.Impl.Prime.Prepare.Budget
