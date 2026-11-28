import LinftySVP.Layered.Impl.Merge.Buffer
import LinftySVP.Layered.Impl.Merge.Draw
import LinftySVP.Layered.Impl.Merge.TariffCoins

/-! Charges for the true parameter loops, bounded sampler, and normalized
append, relative to the original-input price. The row credit decreases only
when the seek cursor consumes left occurrences. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Costs
open Algorithm Model Kit Pilot

def row (A : Instance) := 26*A.n+20
def emit (A : Instance) := 16*A.n
def credit (A : Instance) (left out : ℕ) := row A*left+emit A*out+20
def body (A : Instance) := 700+65*A.n+Draw.bound A.a+(33+24*Buffer.width A)*A.n
def fee (A : Instance) := overhead A.n A.a.S

private theorem index_size (a : Input) : (Tariff.denominator a.n).size ≤ 4*10^7*a.X^6 := by
  have v := Nat.size_le_size (q_denominator_bound a.n)
  rw [Nat.size_pow] at v
  have hh := (Implementation.ClosureThreshold.widths a.n a.S).heightValue
  change h a.n ≤ 10^7*a.X^6 at hh
  have pos : 1 ≤ a.X^6 := Nat.one_le_pow _ _ a.positive
  have dim : a.n ≤ a.X^6 := (by unfold Input.X; omega : a.n ≤ a.X).trans (Nat.le_self_pow (by decide) a.X)
  change (19^a.n*N a.n).size ≤ _
  omega

private theorem draw_cost (a : Input) : Draw.bound a ≤ 2*10^16*a.X^12 := by
  let X := a.X
  have den : (q a.n).den-1 ≤ Tariff.denominator a.n := (Nat.sub_le ..).trans (by
    rw [(Tariff.reduced _).2]; exact Nat.div_le_self ..)
  have m : Nat.clog 2 (q a.n).den ≤ 4*10^7*X^6 := by
    rw [← Tariff.log_pred _ (q a.n).den_pos]; exact (Nat.size_le_size den).trans (index_size a)
  have r : attempts a.n a.S ≤ 10^7*X^6 := Implementation.ClosureThreshold.attempts_value a.n a.S
  have u : 1 ≤ X^6 := Nat.one_le_pow _ _ a.positive
  have e : Nat.clog 2 (q a.n).den+1 ≤ (4*10^7+1)*X^6 := by omega
  have p := Nat.mul_le_mul r e
  have eqn (x : ℕ) : (10^7*x^6)*((4*10^7+1)*x^6) = (10^7*(4*10^7+1))*x^12 := by ring
  rw [eqn] at p
  have pos : 1 ≤ X^12 := Nat.one_le_pow _ _ a.positive
  change 29*attempts a.n a.S*(Nat.clog 2 (q a.n).den+1)+18+27 ≤ 2*10^16*X^12
  rw [Nat.mul_assoc]; omega

theorem start_cost (A : Instance) {red} (call : A.callable red) :
    19+NonemptyStart.bound A.a A.level ≤ 14*A.C+10^10*A.a.X^6 := by
  let a := A.a
  have h := Implementation.ClosureThreshold.widths a.n a.S
  have H : Algorithm.h a.n ≤ 10^7*a.X^6 := h.heightValue
  have depth : computedDepth a.n ≤ 10^7*a.X^6 := h.depthValue
  have log : (Tariff.calls a.n a.S-1).size ≤ 10^7*a.X^6 :=
    (Nat.size_le_size (Nat.sub_le ..)).trans h.callCap
  have denom := index_size a
  have node := (WireFacts.scale call.1).2
  change A.level ≤ 304*(a.n+1)^6 at node
  have d := Nat.pow_le_pow_left (by dsimp [a,Input.X]; omega : a.n+1 ≤ a.X) 6
  have x := Nat.le_self_pow (by decide : 6 ≠ 0) a.X
  have sz : a.S ≤ a.X := by unfold Input.X; omega
  have dim : a.n ≤ a.X := by unfold Input.X; omega
  have one := Nat.one_le_pow 6 a.X a.positive
  change 19+NonemptyStart.bound a A.level ≤ 14*3^a.n+10^10*a.X^6
  unfold NonemptyStart.bound
  omega

private theorem per_total (n B D X : ℕ) (pos : 0 < X) (small : n ≤ X)
    (app : (33+24*B)*n+9 ≤ 10^30*X^95) (draw : D ≤ 2*10^16*X^12) :
    700+65*n+D+(33+24*B)*n+16*n+20 ≤ 10^60*X^128 := by
  have line : X ≤ X^128 := Nat.le_self_pow (by decide) X
  have twelve : X^12 ≤ X^128 := Nat.pow_le_pow_right pos (by decide)
  have ninety : X^95 ≤ X^128 := Nat.pow_le_pow_right pos (by decide)
  have one : 1 ≤ X^128 := Nat.one_le_pow _ _ pos
  omega

theorem per_report (A : Instance) {red} (spec : ReductionSpec red) (call : A.callable red) :
    body A+emit A+20 ≤ fee A := by
  unfold body emit fee
  rw [show overhead A.n A.a.S = 10^60*A.a.X^128 from Implementation.ClosureThreshold.price_eq ..]
  exact per_total A.n (Buffer.width A) (Draw.bound A.a) A.a.X A.a.positive
    (by dsimp [Instance.n,Input.X]; omega) (Buffer.price_bound A spec call) (draw_cost A.a)

def setupBound (A : Instance) := 199+(15*A.C+(52*A.n+33)*A.ys.length+24+
  (A.n*(15*A.C+12)+6))+30
def setupFee (A : Instance) := Merge.setupFee A.n A.a.S A.xs.length A.ys.length

private theorem setup_amount (n C l r v X : ℕ) (pos : 0 < X) (dim : n ≤ X)
    (src : v ≤ 14*C+10^10*X^6) :
    v+(199+(15*C+(52*n+33)*r+24+(n*(15*C+12)+6))+30)+(26*n+20)*(l+1)+40 ≤
      (C+l+r+1)*(10^60*X^128) := by
  let F := 10^60*X^128
  have up : X ≤ X^128 := Nat.le_self_pow (by decide) X
  have pw : X^6 ≤ X^128 := Nat.pow_le_pow_right pos (by decide)
  have one : 1 ≤ X^128 := Nat.one_le_pow _ _ pos
  have f₀ : 10^10*X^6+38*n+320 ≤ F := by dsimp [F]; omega
  have f₁ : 29+15*n ≤ F := by dsimp [F]; omega
  have f₂ : 26*n+20 ≤ F := by dsimp [F]; omega
  have f₃ : 52*n+33 ≤ F := by dsimp [F]; omega
  have cB := Nat.mul_le_mul_right C f₁
  have lB := Nat.mul_le_mul_right l f₂
  have rB := Nat.mul_le_mul_right r f₃
  change _ ≤ (C+l+r+1)*F
  nlinarith only [src,cB,lB,rB,f₀]

theorem setup_price (A : Instance) {red} (call : A.callable red) :
    19+NonemptyStart.bound A.a A.level+setupBound A+row A*(A.xs.length+1)+40 ≤ setupFee A :=
  setup_amount A.n A.C A.xs.length A.ys.length _ A.a.X A.a.positive
    (by dsimp [Instance.n,Input.X]; omega) (start_cost A call)

end LinftySVP.Layered.Main.Impl.Merge.Costs
