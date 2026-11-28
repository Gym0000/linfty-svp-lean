import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitPrefixTransferV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel ReturningHorizonBounds SlideSteps
open private ShortBank.operandCost from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelReadAgreement

def pointerOutside (key : ℕ) (u : Memory) : Instr → Prop
  | .load _ p | .store p _ => (u p).toNat ≠ key
  | _ => True

/-- A freely replaceable word restored at return cannot be loaded even
temporarily. The expensive reference word persists through every prefix. -/
theorem pointerOutside_of_frame {t : Text} {P : Memory → Prop} {u : Memory} (key : ℕ) (pre : P u)
    (free : ∀ v, P (u.update key v)) (det : (fragment ctl (lowered t) 0).all quiet=true)
    (contract : ∃ b : Budget, ∀ a, P a → ∃ z k, Steps b.window t a z k ∧ k≤b.steps ∧ z key=a key) :
    AtSteps (fragment ctl (lowered t) 0) (Executed.count t u) (⟨0,u,false,0,0⟩ : State) (pointerOutside key) := by
  have stores := VisitAccess.store_excluded key pre free det contract
  obtain ⟨b,rule⟩ := contract
  let prog := fragment ctl (lowered t) 0
  let T := b.window.unit (lowered t).size*b.steps
  let a := u.update key (↑(2^T : ℕ))
  have big : T<bits (a key) := by simp [a,bits,FasterSVP.RAM.bits,Nat.size_pow]
  obtain ⟨z,k,st,bd,fr⟩ := rule a (free _)
  obtain ⟨v,j,ordinary,_,_⟩ := rule u pre
  let s : State := ⟨0,a,false,0,0⟩
  obtain ⟨endSt,_,_,on,go⟩ := st s rfl
  have span := go prog rfl (At.self _) (lowered t).size (by simp [s])
  have paid : b.window.unit (lowered t).size*k ≤ T := Nat.mul_le_mul_left _ bd
  have bill : endSt.time≤T := (by simpa [s] using span.time : endSt.time≤_).trans paid
  have reach : endSt∈(run prog k s).support := by rw [span.run]; simp
  let read (m : Memory) (i : Instr) := ∀ d p, i=.load d p → (m p).toNat ≠ key
  have noLoad : AtSteps prog k s read := by
    rintro n hn x hx live _ fetch d p rfl hit
    let next := deterministicState x (.load d p)
    have step := step_deterministic prog x (.load d p) live fetch (by simp) (by simp)
    have after : next∈(run prog (n+1) s).support := by
      rw [run_add]; exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨x,hx,by rw [run_one,step]; simp [next]⟩
    obtain ⟨e,he⟩ := (run prog (k-(n+1)) next).support_nonempty
    have last : e∈(run prog k s).support := by
      rw [show k=n+1+(k-(n+1)) by omega,run_add]
      exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨_,after,he⟩
    rw [span.run] at last
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp last
    have cash : x.time+instructionCost x.mem (.load d p)≤T := (FasterSVP.RAM.run_time_mono _ _ _ _ he).trans bill
    have wb := ShortBank.operandCost x.mem (.load d p) _ (by simp [operands] : x.mem (x.mem p).toNat ∈ _)
    rw [hit,RegisterRestore.every_prefix st key fr (paid.trans_lt big) n hn.le x hx] at wb
    omega
  have pair : Unread {key} T a u := by
    intro i
    by_cases h : i=key
    · subst i; exact Or.inr ⟨by simp,big⟩
    · exact Or.inl (by simp [a,Finsupp.update_apply,h])
  have moved := (VisitAccess.transferChecks det reach rfl (on rfl) bill (⟨0,u,false,0,0⟩) rfl rfl pair noLoad (by
    rintro x y _ same cost good d p rfl
    have bound := ShortBank.operandCost x (.load d p) _ (by simp [operands] : x p∈_)
    rw [(same p).resolve_right (by rintro ⟨_,h⟩; omega)]
    exact good d p rfl)).2
  rw [Executed.of_steps ordinary,←((unreadSteps det st ordinary paid pair).1)] at stores ⊢
  intro n hn x hx live i fetch
  cases i with
  | load d p => exact moved n hn x hx live _ fetch d p rfl
  | store p d => exact stores n hn x hx live _ fetch p d rfl
  | _ => trivial

theorem pointerOutside_of_paid {t : Text} {P Q : Memory → Prop} {A : Finset ℕ} {fee : ℕ}
    (spec : Paid t A P Q fee) (det : (fragment ctl (lowered t) 0).all quiet=true)
    {u : Memory} (pre : P u) (key : ℕ) (outside : key∉A) (free : ∀ z, P (u.update key z)) :
    AtSteps (fragment ctl (lowered t) 0) (Executed.count t u) (⟨0,u,false,0,0⟩ : State) (pointerOutside key) := by
  obtain ⟨b,go⟩ := spec
  apply pointerOutside_of_frame key pre free det
  refine ⟨{b with steps := fee},fun a ha => ?_⟩
  obtain ⟨z,k,st,le,fr,_⟩ := go b.window b.fits_window a ha
  exact ⟨z,k,st,le,fr key outside⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
