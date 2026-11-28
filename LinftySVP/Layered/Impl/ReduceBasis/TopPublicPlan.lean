import LinftySVP.Layered.Impl.ReduceBasis.TopPublicFrame
import LinftySVP.Layered.Assembly.Final

/-! Public-window plan for the remaining resource row. Every phase runs in
the caller's actual public window. Child charges enter only through each
round's allowance, so any per-query bound (for example a query work plus an
interface overhead) can be used once its round total is below that round's
model work. Child budgets are compared with the public window through one
page above the child frame and the standard word width. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

/-! ### Merged accounting -/

theorem rounds_zero_work {n} (A : RationalBasis n) : (rounds A 0).work=1 := rfl

/-- Each round pays its own loop test from its model work. -/
theorem loop_pooled {n} (A : RationalBasis n) (fees : ℕ → ℕ)
    (each : ∀ j : Fin n, fees j.val+3 ≤ (oneRound (rounds A j.val).out j).work) :
    ∀ fuel j, j+fuel=n → loopAllowance fees fuel j+(rounds A j).work ≤ 3+(rounds A n).work := by
  intro fuel
  induction fuel with
  | zero =>
    intro j h
    obtain rfl : j=n := by omega
    simp only [loopAllowance]; omega
  | succ fuel ih =>
    intro j h
    have hj : j<n := by omega
    have step : (rounds A (j+1)).work=(rounds A j).work+(oneRound (rounds A j).out ⟨j,hj⟩).work :=
      (rounds_next A ⟨j,hj⟩).2
    have pay : fees j+3 ≤ (oneRound (rounds A j).out ⟨j,hj⟩).work := each ⟨j,hj⟩
    have rest := ih (j+1) (by omega)
    simp only [loopAllowance]
    omega

/-- The entry, every loop test and the last cut-0 pass are paid by the
first unit and the final arithmetic charge; each round by its own work. -/
theorem pooled_of_rounds {n} (A : RationalBasis n) (E F : ℕ) (fees : ℕ → ℕ)
    (each : ∀ j : Fin n, fees j.val+3 ≤ (oneRound (rounds A j.val).out j).work)
    (last : E+F+2 ≤ arithmeticFee (width (rounds A n).out+width (reduceSuffix (rounds A n).out 0))) :
    E+loopAllowance fees n 0+F ≤ (runReduction A).work := by
  have loop := loop_pooled A fees each n 0 (Nat.zero_add _)
  rw [rounds_zero_work] at loop
  rw [final_work]
  omega

/-! ### Public phases -/

/-! ### Child frames against the public window -/

/-- A child budget measured from its own frame: one page of addresses and
the standard width plus address bits. This is independent of the caller. -/
def RelativeBudget (a : Input) (p : ℕ) (b : Budget) : Prop :=
  b.top ≤ p+page a.n a.S ∧ b.width ≤ stdWidth a+addressBits (p+page a.n a.S)+2

theorem RelativeBudget.fits {a : Input} {p : ℕ} {b : Budget} {w : Window} (h : RelativeBudget a p b)
    (room : p+page a.n a.S ≤ w.hi) (wide : stdWidth a ≤ w.width) : b.fits w := by
  refine ⟨h.1.trans room,h.2.trans ?_⟩
  have bits := Nat.size_le_size room
  change stdWidth a+(p+page a.n a.S).size+2 ≤ w.width+(max w.hi 0).size+2
  rw [Nat.max_zero]; omega

/-- All three child calls of a round (query, shortVia frame and install
frame) start at the cursor of the root frame. One page above it is public. -/
theorem childRoom {a : Input} {w : Window} {A : RationalBasis a.n} (sz : sized w a 2 (wordsB A)) :
    workBase (frameBase w a.n) a.n+page a.n a.S ≤ w.hi := by
  have space := sz.1
  rw [BasisPacket.payload_length] at space
  have num := numericRoom (frameBase w a.n) a.n a.S
  have base := rootWords (frameBase w a.n) a.n
  have lim : LLL.limit (workBase (frameBase w a.n) a.n) a.n a.n=
      workBase (frameBase w a.n) a.n+4+14*a.n+12*(a.n*a.n) := by
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU
      SizePass.baseC Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG
    ring
  unfold frameBase at *
  omega

/-- A relative child budget fits every public window of an available call. -/
theorem childFits {a : Input} {w : Window} {A : RationalBasis a.n} (sz : sized w a 2 (wordsB A)) {b : Budget}
    (h : RelativeBudget a (workBase (frameBase w a.n) a.n) b) : b.fits w :=
  h.fits (childRoom sz) sz.2

/-! ### The two consumed child interfaces, in relative form

Reachable requests are exactly the frozen domain together with its word
bound. The projected block of round j is the child input at that round. -/

def ReachableRequest (a : Input) (A : RationalBasis a.n) : Prop :=
  (ValidInput A ∧ ∃ ell ∈ scaleGrid a.B a.valid.1, ∃ g, GammaAt a ell g ∧ A=g.basis) ∧
    ∀ z∈wordsB A, bits z ≤ payloadBits a

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top

namespace LinftySVP.Layered.Main.Impl.ReduceBasis
open Algorithm Structured Kit C5 Assembly

end LinftySVP.Layered.Main.Impl.ReduceBasis
