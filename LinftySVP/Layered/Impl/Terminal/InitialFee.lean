import LinftySVP.Layered.Impl.Terminal.Bootstrap
import LinftySVP.Layered.Impl.Merge.TariffBase

/-! Compute both initial counters by the original square-and-multiply
program. Their numeric values, including all intermediate powers, fit in the
allocated page before they can be used by the first guard. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
open Algorithm Structured Model Kit

def feeSeed : Ops := [.mul 44 44 42,.add 91 40 80,.add 91 91 Machine.one]
def multiplyFee : Ops := [.const 92 (10^60),.mul 45 45 92,.mul 44 44 45]
def feeParts : List Text := [Merge.Machine.literalPower 44 89 8,block feeSeed,
  Merge.Machine.literalPower 45 91 128,block multiplyFee]
def feeWrites : Finset ℕ := {44,45,91,92,213}

private theorem powWords {w : Window} {v e : ℕ} (pos : 0 < v) (fit : v^e ≤ w.hi) :
    ∀ i ≤ e, (v^i).size ≤ (w.env 0).width :=
  fun i hi => Merge.Rank.address_word w ((Nat.pow_le_pow_right pos hi).trans fit)

local macro "fee_trace" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [Merge.Words.valid,Merge.Words.Instruction.legal,
    Merge.Words.Instruction.put,Merge.Words.Instruction.dest,Merge.Words.Instruction.value,
    Merge.Words.replay,Finsupp.update_apply, *] <;> (repeat' apply And.intro) <;>
    first | assumption | rfl | omega | skip))

private theorem seed_path {w : Window} {m : Memory} {n S a c : ℕ} (raw : m 44=a) (cap : m 42=c)
    (dim : m 40=n) (sz : m 80=S) (one : m 241=1) (ar : a ≤ w.hi) (cr : c ≤ w.hi)
    (xroom : n+S+1 ≤ w.hi) (room : 256 < w.hi) :
    let u := evalBlock feeSeed m
    Steps w (block feeSeed) m u 3 ∧ SameOutside ({44,91}:Finset ℕ) m u ∧
      u 44 = ((a*c : ℕ) : ℤ) ∧ u 91 = ((n+S+1 : ℕ) : ℤ) := by
  let tr : List Merge.Words.Instruction := [.mul 44 44 42 a c,.add 91 40 80 n S,.add 91 91 241 (n+S) 1]
  have ok : Merge.Words.valid w {44,91} tr m := by unfold tr; fee_trace
  obtain ⟨safe,write,eqn⟩ := Merge.Words.trace (show ctl < w.hi from room) ok
  change safeBlock w feeSeed m at safe
  change writesIn {44,91} feeSeed m at write
  change evalBlock feeSeed m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame write,?_⟩
  rw [eqn]; unfold tr; fee_trace

private theorem paid_path {w : Window} {m : Memory} {v y : ℕ} (initial : m 44 = v) (power : m 45 = y)
    (vr : v ≤ w.hi) (price : 10^60*y ≤ w.hi) (yr : y ≤ w.hi) (constant : 10^60 ≤ w.hi) (room : 256 < w.hi) :
    let u := evalBlock multiplyFee m
    Steps w (block multiplyFee) m u 3 ∧ SameOutside ({44,45,92}:Finset ℕ) m u ∧
      u 45 = ((y*10^60 : ℕ) : ℤ) ∧ u 44 = ((v*(y*10^60) : ℕ) : ℤ) := by
  let tr : List Merge.Words.Instruction :=
    [.lit 92 (10^60 : ℕ),.mul 45 45 92 y (10^60),.mul 44 44 45 v (y*10^60)]
  have ok : Merge.Words.valid w {44,45,92} tr m := by unfold tr; fee_trace
  obtain ⟨safe,write,eqn⟩ := Merge.Words.trace (show ctl < w.hi from room) ok
  change safeBlock w multiplyFee m at safe
  change writesIn {44,45,92} multiplyFee m at write
  change evalBlock multiplyFee m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame write,?_⟩
  rw [eqn]; unfold tr; fee_trace

theorem fee_path (a : Input) {w : Window} {m : Memory} (input : Inputs a m) (one : m 241 = 1)
    (room : 256 < w.hi) (pageFit : page a.n a.S ≤ w.hi) :
    ∃ u k, Steps w (Machine.seqs feeParts) m u k ∧ k ≤ 34 ∧ SameOutside feeWrites m u ∧
      u 44 = (Wcap a.n a.S : ℤ) ∧ u 45 = (overhead a.n a.S : ℤ) := by
  let val := (2^h a.n)^8*3^a.n
  let price := overhead a.n a.S
  have wcap : Wcap a.n a.S = val*price := Merge.Tariff.budget_eq a
  have pr : 0 < price := Implementation.ClosureThreshold.price_pos ..
  have limit := (Query.budget_le_page a.n a.S).trans pageFit
  rw [wcap] at limit
  have vfit : val ≤ w.hi := (Nat.le_mul_of_pos_right _ pr).trans limit
  have ffit : price ≤ w.hi := (Nat.le_mul_of_pos_left _ (by (dsimp [val]; positivity))).trans limit
  have yfit : a.X^128 ≤ w.hi := (Nat.le_mul_of_pos_left _ (by decide : 0 < 10^60)).trans ffit
  have constant : 10^60 ≤ w.hi := (Nat.le_mul_of_pos_right _ (by positivity : 0 < a.X^128)).trans ffit
  have hbound : (2^h a.n)^8 ≤ w.hi := (Nat.le_mul_of_pos_right _ (by positivity : 0 < (3:ℕ)^a.n)).trans vfit
  obtain ⟨t,k₁,raise,b₁,f₁,hw⟩ := Merge.Powers.literal (w := w) 44 89 8 (2^h a.n)
    (by decide) (by decide) input.precision input.zero room (powWords (by positivity) hbound)
  obtain ⟨seed,f₂,v,x⟩ := seed_path (w := w) hw ((f₁ 42 (by decide)).trans input.spaceFactor)
    ((f₁ 40 (by decide)).trans input.dim) ((f₁ 80 (by decide)).trans input.size) ((f₁ 241 (by decide)).trans one)
    hbound ((page_factors ..).1.trans pageFit) ((Nat.le_self_pow (by decide : 128 ≠ 0) a.X).trans yfit) room
  have first := f₁.union_trans f₂
  obtain ⟨t',k₂,pow,b₂,f₃,raw⟩ := Merge.Powers.literal (w := w) 45 91 128 a.X (by decide) (by decide)
    x ((first 12 (by decide)).trans input.zero) room (powWords a.positive yfit)
  obtain ⟨last,f₄,fee,work⟩ := paid_path (w := w) ((f₃ 44 (by decide)).trans v) raw vfit ffit yfit constant room
  have xf : a.X^128*10^60 = price := Nat.mul_comm ..
  rw [xf] at fee work
  exact ⟨_,_,raise.seq (seed.seq (pow.seq (last.seq (Steps.skip w _)))),by omega,
    ((first.union_trans f₃).union_trans f₄).mono (by decide),show _ by rw [wcap]; exact work,fee⟩

end LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
