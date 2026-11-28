import LinftySVP.Algorithm.ReservationCompute
import LinftySVP.Algorithm.ReservationCaps
import LinftySVP.Algorithm.TrustedPrimeHeightResources
import LinftySVP.Implementation.MatrixParsingResources
import LinftySVP.Random.Calls

/-! A12: the exact integer threshold formulas and their original-size
representation envelope.  The global call allocation is a finite ceiling
that W12 must cover with the actual execution's calls.  This file proves
neither reservation expectations nor that call-coverage obligation. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace LinftySVP.Implementation.ClosureThreshold
open Algorithm
open scoped ENNReal

/-- `S` is the original tagged input length, never an exponential allocation. -/
def argument (n S : ℕ) : ℕ := n+S+1

/-- One fixed polynomial price, chosen before the input is read. -/
def price (n S : ℕ) : ℕ := BasicRun.ReservationCompute.amount (n+S)

/-- The paper's list cap, with the exact computed list intensity. -/
def Lmax (n : ℕ) : ℕ := N n*2^(2*h n)

/-- The original work cap with the fixed polynomial price substituted. -/
def Wmax (n S : ℕ) : ℕ := ReservationCaps.Wmax n (price n S)

/-- This is the polynomial scale-count allowance exported by A06. -/
def scaleAllowance (S : ℕ) : ℕ := 10000*(S+1)^7

/-- A finite allocation for all scales, node calls and charged search work.
Actual coverage by a complete basic run is the W12 obligation. -/
def calls (n S : ℕ) : ℕ :=
  scaleAllowance S*(Q n+1)*(Wmax n S+3*N n*(n+1)+n+1)

/-- All samplers use the already shared finite rejection-attempt budget. -/
def attempts (n S : ℕ) : ℕ := Random.Calls.attemptBudget (calls n S) n

def width (n S : ℕ) : ℕ := 10000000*(argument n S)^6

theorem price_eq (n S : ℕ) : price n S=10^60*(n+S+1)^128 := rfl
theorem Lmax_eq (n : ℕ) : Lmax n=2^(3*h n)*k n*2^(2*h n) := rfl
theorem Wmax_eq (n S : ℕ) :
    Wmax n S=3^n*2^(8*h n)*(10^60*(n+S+1)^128) := rfl

theorem price_pos (n S : ℕ) : 0<price n S := by
  rw [price_eq]; positivity
theorem Lmax_pos (n : ℕ) : 0<Lmax n := by
  exact Nat.mul_pos (N_pos n) (by positivity)
theorem scaleAllowance_pos (S : ℕ) : 0<scaleAllowance S := by
  unfold scaleAllowance; positivity
theorem calls_pos (n S : ℕ) : 0<calls n S := by
  unfold calls
  exact Nat.mul_pos (Nat.mul_pos (scaleAllowance_pos S) (by omega)) (by omega)

theorem attempts_eq (n S : ℕ) :
    attempts n S=Nat.clog 2 (calls n S)+n+20 := by
  simp [attempts,Random.Calls.attemptBudget,Random.randomAttemptBudget,
    Nat.ne_of_gt (calls_pos n S)]

theorem attempts_pos (n S : ℕ) : 0<attempts n S := by
  rw [attempts_eq]; omega

/-- The shared sampler theorem applies to precisely the allocated call cap. -/
theorem random_error (n S : ℕ) :
    (calls n S : ℝ≥0∞)*((2 : ℝ≥0∞)⁻¹)^attempts n S ≤
      ((2 : ℝ≥0∞)⁻¹)^(n+20) := Random.Calls.total_error_le (calls n S) n

private theorem bits_le (a : ℕ) : addressBits a≤a :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem clog_le_bits (a : ℕ) : Nat.clog 2 a≤addressBits a :=
  Nat.clog_le_of_le_pow (Nat.le_of_lt (Nat.size_le.mp le_rfl))

theorem k_bits (n : ℕ) : addressBits (k n)≤2*n+1 := by
  have hp:=addressBits_pow_le 3 n
  have hk:=Nat.size_le_size (k_le_three_pow n)
  change addressBits (k n)≤addressBits (3^n) at hk
  rw [show addressBits 3=2 by decide] at hp
  omega

theorem N_bits (n : ℕ) : addressBits (N n)≤6*h n+2*n+2 := by
  have hm:=addressBits_mul_le (2^(3*h n)) (k n)
  have hp:=addressBits_pow_le 2 (3*h n)
  have hk:=k_bits n
  rw [show addressBits 2=2 by decide] at hp
  change addressBits (N n)≤addressBits (2^(3*h n))+addressBits (k n) at hm
  omega

theorem Lmax_bits (n : ℕ) : addressBits (Lmax n)≤10*h n+2*n+3 := by
  have hm:=addressBits_mul_le (N n) (2^(2*h n))
  have hp:=addressBits_pow_le 2 (2*h n)
  have hn:=N_bits n
  rw [show addressBits 2=2 by decide] at hp
  change addressBits (Lmax n)≤addressBits (N n)+addressBits (2^(2*h n)) at hm
  omega

theorem price_bits (n S : ℕ) :
    addressBits (price n S)≤201+128*(n+S+1) := by
  have hm:=addressBits_mul_le (10^60) ((n+S+1)^128)
  have hp:=addressBits_pow_le (n+S+1) 128
  have hz:=bits_le (n+S+1)
  rw [show addressBits (10^60)=200 by decide] at hm
  rw [price_eq]
  omega

theorem scaleAllowance_bits (S : ℕ) :
    addressBits (scaleAllowance S)≤15+7*(S+1) := by
  have hm:=addressBits_mul_le 10000 ((S+1)^7)
  have hp:=addressBits_pow_le (S+1) 7
  have hs:=bits_le (S+1)
  rw [show addressBits 10000=14 by decide] at hm
  change addressBits (scaleAllowance S)≤addressBits 10000+addressBits ((S+1)^7) at hm
  rw [show addressBits 10000=14 by decide] at hm
  omega

theorem Wmax_bits (n S : ℕ) :
    addressBits (Wmax n S)≤16*h n+2*n+203+128*(n+S+1) := by
  have hm:=addressBits_mul_le (3^n*2^(8*h n)) (price n S)
  have hm':=addressBits_mul_le (3^n) (2^(8*h n))
  have h3:=addressBits_pow_le 3 n
  have h2:=addressBits_pow_le 2 (8*h n)
  have hp:=price_bits n S
  rw [show addressBits 3=2 by decide] at h3
  rw [show addressBits 2=2 by decide] at h2
  change addressBits (Wmax n S)≤addressBits (3^n*2^(8*h n))+addressBits (price n S) at hm
  omega

theorem Q_bits (n : ℕ) : addressBits (Q n)≤2*computedDepth n+5 := by
  have hp:=addressBits_pow_le 2 (computedDepth n+2)
  rw [show addressBits 2=2 by decide] at hp
  change addressBits (Q n)≤_ at hp
  omega

theorem calls_bits (n S : ℕ) :
    addressBits (calls n S)≤
      22*h n+2*computedDepth n+6*n+7*(S+1)+128*(n+S+1)+235 := by
  have hs:=scaleAllowance_bits S
  have hq:=Q_bits n
  have hw:=Wmax_bits n S
  have hN:=N_bits n
  have hn:=bits_le n
  have hn1:=bits_le (n+1)
  have hq1:=MatrixParsing.addressBits_add_le (Q n) 1
  have hthreeN:=addressBits_mul_le 3 (N n)
  have hnode:=addressBits_mul_le (3*N n) (n+1)
  have ht1:=MatrixParsing.addressBits_add_le (Wmax n S) (3*N n*(n+1))
  have ht2:=MatrixParsing.addressBits_add_le (Wmax n S+3*N n*(n+1)) n
  have ht3:=MatrixParsing.addressBits_add_le (Wmax n S+3*N n*(n+1)+n) 1
  have hc1:=addressBits_mul_le (scaleAllowance S) (Q n+1)
  have hc2:=addressBits_mul_le (scaleAllowance S*(Q n+1))
    (Wmax n S+3*N n*(n+1)+n+1)
  rw [show addressBits 1=1 by decide] at hq1 ht3
  rw [show addressBits 3=2 by decide] at hthreeN
  change addressBits (calls n S)≤_ at hc2
  omega

/-- Every published integer has an explicit polynomial word width in the
original dimension and input length.  The attempt *value* is also polynomial,
which bounds the actual finite rejection loop rather than just its counter. -/
structure Widths (n S : ℕ) : Prop where
  dimension : addressBits n≤width n S
  heightValue : h n≤width n S
  height : addressBits (h n)≤width n S
  depthValue : computedDepth n≤width n S
  depth : addressBits (computedDepth n)≤width n S
  nodes : addressBits (Q n)≤width n S
  root : addressBits (k n)≤width n S
  intensity : addressBits (N n)≤width n S
  listCap : addressBits (Lmax n)≤width n S
  price : addressBits (ClosureThreshold.price n S)≤width n S
  workCap : addressBits (Wmax n S)≤width n S
  scales : addressBits (scaleAllowance S)≤width n S
  callCap : addressBits (calls n S)≤width n S
  callLogValue : Nat.clog 2 (calls n S)≤width n S
  attemptValue : attempts n S≤width n S
  attemptCap : addressBits (attempts n S)≤width n S

theorem widths (n S : ℕ) : Widths n S := by
  let z:=argument n S
  have hz : 1≤z := by dsimp [z,argument]; omega
  have hzpow : z≤z^6 := by
    simpa using Nat.pow_le_pow_right hz (by decide : 1≤6)
  have hh : h n≤100000*z^6 :=
    (TrustedPrimeHeight.h_bound n).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [z,argument];omega) 6))
  have hd : computedDepth n≤304*z^6 := by
    apply (computedDepth_le_searchBound n).trans
    unfold depthSearchBound
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [z,argument];omega) 6)
  have hbn:=bits_le n
  have hbh:=bits_le (h n)
  have hbd:=bits_le (computedDepth n)
  have hbq:=Q_bits n
  have hbk:=k_bits n
  have hbN:=N_bits n
  have hbL:=Lmax_bits n
  have hbp:=price_bits n S
  have hbw:=Wmax_bits n S
  have hbs:=scaleAllowance_bits S
  have hbc:=calls_bits n S
  have hclog:=clog_le_bits (calls n S)
  have hatt:=attempts_eq n S
  have hba:=bits_le (attempts n S)
  have he : n+S+1=z := rfl
  rw [he] at hbp hbw hbc
  constructor <;> change _≤10000000*z^6 <;> omega

theorem N_width (n S : ℕ) : addressBits (N n)≤width n S := (widths n S).intensity
theorem Lmax_width (n S : ℕ) : addressBits (Lmax n)≤width n S := (widths n S).listCap
theorem Wmax_width (n S : ℕ) : addressBits (Wmax n S)≤width n S := (widths n S).workCap
theorem calls_width (n S : ℕ) : addressBits (calls n S)≤width n S := (widths n S).callCap
theorem attempts_value (n S : ℕ) : attempts n S≤width n S := (widths n S).attemptValue
theorem attempts_width (n S : ℕ) : addressBits (attempts n S)≤width n S := (widths n S).attemptCap

end LinftySVP.Implementation.ClosureThreshold
