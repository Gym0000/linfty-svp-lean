import LinftySVP.Layered.Impl.Amplify.Rounds

/-! The whole C13 text and its counted law against `amplified`. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Amplify
open Algorithm Structured Model Kit Calls Compose

/-! ### The counted law -/

def step (r : Reduction) (a : Input) (b : Candidate a.B) : Comp (Candidate a.B) :=
  (basicLaw r a).bind fun y => Comp.pure (update b y.val)

def iter (r : Reduction) (a : Input) : ℕ → Candidate a.B → Comp (Candidate a.B)
  | 0, b => Comp.pure b
  | k+1, b => (step r a b).bind (iter r a k)

theorem iter_succ (r : Reduction) (a : Input) (k : ℕ) (b : Candidate a.B) :
    iter r a (k+1) b = (iter r a k b).bind (step r a) := by
  induction k generalizing b with
  | zero => simp [iter]
  | succ k ih =>
    show (step r a b).bind (iter r a (k+1)) = ((step r a b).bind (iter r a k)).bind (step r a)
    rw [Comp.bind_assoc]
    exact congrArg _ (funext fun b' => ih b')

theorem loopLaw_eq (r : Reduction) (a : Input) (k : ℕ) (b : Candidate a.B) :
    loopLaw r a k b = Comp.pay (k*(roundCost a+3)+3) (iter r a k b) := by
  induction k generalizing b with
  | zero => simp [loopLaw,iter]
  | succ k ih =>
    show Comp.pay 3 ((Comp.pay (roundCost a) (step r a b)).bind (loopLaw r a k)) =
      Comp.pay ((k+1)*(roundCost a+3)+3) ((step r a b).bind (iter r a k))
    rw [pay_bind,show loopLaw r a k = fun b' => Comp.pay (k*(roundCost a+3)+3) (iter r a k b') from funext ih,
      bind_pay,Comp.pay_pay,Comp.pay_pay]
    congr 1; ring

theorem repeat_eq (r : Reduction) (a : Input) (k : ℕ) :
    repeatBasic r a.B a.valid k = Comp.pay (k*(2*overhead a.n a.S)) (iter r a k (initial a.B a.valid)) := by
  induction k with
  | zero => simp [repeatBasic,iter,pay_zero]
  | succ k ih =>
    have hstep : ∀ best : Candidate a.B, ((basic r a.B a.valid).bind fun o =>
        costed (2*overhead a.n a.S) (prefer best o.best)) = Comp.pay (2*overhead a.n a.S) (step r a best) := by
      intro best
      simp only [costed,bind_pay,step,basicLaw,mapC,Comp.bind_assoc,Comp.pure_bind,prefer,update,
        checked_candidate a.B a.valid]
    rw [repeatBasic,ih,pay_bind]
    simp only [hstep]
    rw [bind_pay,Comp.pay_pay,← iter_succ]
    generalize overhead a.n a.S = O
    rw [show k*(2*O)+2*O = (k+1)*(2*O) by ring]

def startCost (a : Input) := 34*a.S+26*a.n+119
def endCost (a : Input) := 16*a.n+21

def myLaw (r : Reduction) (a : Input) : Comp (Candidate a.B) :=
  (Comp.pay (startCost a) (Comp.pure (initial a.B a.valid))).bind fun b0 =>
    (loopLaw r a (R a) b0).bind fun b => Comp.pay (endCost a) (Comp.pure b)

theorem myLaw_eq (r : Reduction) (a : Input) :
    myLaw r a = Comp.pay (startCost a+(R a*(roundCost a+3)+3)+endCost a) (iter r a (R a) (initial a.B a.valid)) := by
  simp only [myLaw,loopLaw_eq,pay_bind,bind_pay,Comp.bind_pure,Comp.pay_pay,Comp.pure_bind]
  congr 1; ring

theorem overhead_eq (n S : ℕ) : overhead n S = 10^60*(n+S+1)^128 := rfl

theorem glue_le (a : Input) :
    startCost a+(R a*(roundCost a+3)+3)+endCost a ≤ R a*(2*overhead a.n a.S) := by
  have one : 1 ≤ R a := Amplification.repetitions_pos a.valid.1
  have boot := seeded_size a
  change len a+1 ≤ 8+2*a.n*a.n+2*a.n+2*(54*(a.n+a.S+1)^7+1) at boot
  have p1 : a.n+a.S+1 ≤ (a.n+a.S+1)^7 := Nat.le_self_pow (by decide) _
  have p7 : (a.n+a.S+1)^7 ≤ (a.n+a.S+1)^128 := Nat.pow_le_pow_right (by omega) (by decide)
  have sq : a.n*a.n ≤ (a.n+a.S+1)^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have nn : 2*a.n*a.n = 2*(a.n*a.n) := by ring
  have hS : a.S ≤ (a.n+a.S+1)^7 := (by omega : a.S ≤ a.n+a.S+1).trans p1
  have hn : a.n ≤ (a.n+a.S+1)^7 := (by omega : a.n ≤ a.n+a.S+1).trans p1
  have hnn : a.n*a.n ≤ (a.n+a.S+1)^7 := sq.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have h1 : 1 ≤ (a.n+a.S+1)^7 := Nat.one_le_pow _ _ (by omega)
  have ov := overhead_eq a.n a.S
  have rc : roundCost a+3 = overhead a.n a.S+(8*len a+16*(a.n*a.n)+48*a.n+140) := by
    unfold roundCost; omega
  unfold startCost endCost
  rw [rc]
  generalize (a.n+a.S+1)^7 = Y at boot hS hn hnn h1 p7
  generalize (a.n+a.S+1)^128 = Z at p7 ov
  have small : 34*a.S+26*a.n+119+3+(16*a.n+21)+(8*len a+16*(a.n*a.n)+48*a.n+140) ≤ overhead a.n a.S := by
    omega
  generalize overhead a.n a.S = O at small ⊢
  generalize 8*len a+16*(a.n*a.n)+48*a.n+140 = P at small ⊢
  generalize R a = k at one ⊢
  generalize 34*a.S+26*a.n+119 = c₀ at small ⊢
  generalize 16*a.n+21 = c₆ at small ⊢
  have h1 : k*(c₀+3+c₆+P) ≤ k*O := Nat.mul_le_mul_left k small
  have h2 : c₀+3+c₆ ≤ k*(c₀+3+c₆) := Nat.le_mul_of_pos_left _ (by omega)
  have e1 : k*(O+P) = k*O+k*P := by ring
  have e2 : k*(c₀+3+c₆+P) = k*(c₀+3+c₆)+k*P := by ring
  have e3 : k*(2*O) = k*O+k*O := by ring
  omega

/-- The counted law of the text is cheaper on every outcome than `amplified`. -/
theorem law_dominated (r : Reduction) (a : Input) :
    (myLaw r a).value = (amplified r a.B a.valid).value ∧
    ∀ y k, (y,k) ∈ (myLaw r a).dist.support →
      ∃ j, (y,j) ∈ (amplified r a.B a.valid).dist.support ∧ k ≤ j := by
  have e₂ : amplified r a.B a.valid = Comp.pay (R a*(2*overhead a.n a.S)) (iter r a (R a) (initial a.B a.valid)) :=
    repeat_eq r a _
  rw [myLaw_eq r a,e₂]
  refine ⟨by simp,?_⟩
  intro y k hk
  simp only [Comp.pay,Comp.tick,Comp.bind,PMF.pure_bind,PMF.mem_support_map_iff] at hk ⊢
  obtain ⟨⟨y',k'⟩,hy,he⟩ := hk
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl⟩ := he
  exact ⟨_,⟨(y',k'),hy,rfl⟩,by have := glue_le a; omega⟩

end LinftySVP.Layered.Main.Impl.Amplify
