import LinftySVP.Layered.Refine

/-! Input changes and reusable rules for counted models and loops. -/

noncomputable section
namespace LinftySVP.Layered
open Algorithm Structured Constructors.Resources

theorem guarded_get {P : HProp} {h : Heap} {r n : ℕ} {b : Bool}
    (guard : guarded P r b h) (read : h r = some (n : ℤ)) : decide (0 < n) = b := by
  obtain ⟨_,z,hz,hb⟩ := guard
  rw [read,Option.some.injEq] at hz
  simpa [← hz] using hb

namespace Refines
variable {α β γ : Type*} {ctl L U V : ℕ} {a : Stmt} {entry : Memory → Prop}
  {e : Envelope} {ca : Returning ctl a entry} {P : α → HProp} {Q : β → HProp}
  {dm : Memory → β} {f : α → Comp β}

/-- Restrict the input representation and change the common operation price upwards. -/
theorem restrict_input (h : Refines ca P Q dm f U L e) (g : γ → α) {R : γ → HProp}
    (ent : ∀ x, R x ⊢ₕ P (g x)) (le : U ≤ V) :
    Refines ca R Q dm (fun x => f (g x)) V L e := by
  have lift x F {m} := @holds_mono _ _ (sep_mono (ent x) (fun _ t => t : F ⊢ₕ F)) m
  refine ⟨fun x m hm => h.valid _ m (holds_mono (ent x) hm),h.unique,
    fun x s F hs => h.represents _ s F (lift x F hs),
    fun x s F hs => h.distribution _ s F (lift x F hs),?_,
    fun x prog s F hs => h.prefix _ prog s F (lift x F hs)⟩
  intro x s F hs live place z hz k hk
  exact (h.time _ s F (lift x F hs) live place z hz k hk).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right k le) _)

/-- Assemble a family of rules whose framed continuation can retain the input index. -/
theorem per_input (unique : ∀ b m, holds (Q b) m → dm m = b)
    (build : ∀ x, (∃ m, holds (P x) m) →
      Refines ca (fun _ : Unit => P x) Q dm (fun _ => f x) U L e) :
    Refines ca P Q dm f U L e :=
  ⟨fun x m h => (build x ⟨m,h⟩).valid () m h,unique,
   fun x s F h => (build x ⟨_,holds_left h⟩).represents () s F h,
   fun x s F h => (build x ⟨_,holds_left h⟩).distribution () s F h,
   fun x s F h => (build x ⟨_,holds_left h⟩).time () s F h,
   fun x prog s F h => (build x ⟨_,holds_left h⟩).prefix () prog s F h⟩
end Refines

namespace Refines

/-- One fair bit followed by a fixed-cost refinement supplied separately for each bit. -/
theorem coin_then {β : Type*} {ctl d L U k : ℕ} {code : Stmt} {entry : Memory → Prop}
    {c : Returning ctl code entry} {e : Envelope} {P F : HProp} {old : ℤ}
    {Q : β → HProp} {decode : Memory → β} {out : Bool → β}
    (next : Next (Returning.atom ctl (.fairBit d)) c) (safe : d < e.cells) (cost : 1 + addressBits d ≤ U)
    (pre : P ⊢ₕ (d ↦ₕ old) ∗ F)
    (branch : ∀ b : Bool, Triple c ((d ↦ₕ (if b then 1 else 0)) ∗ F) (Q (out b)) (U*k) L e)
    (unique : ∀ y m, holds (Q y) m → decode m = y) :
    Refines next.exec (fun _ : Unit => P) Q decode
      (fun _ => Comp.coin.bind fun b => Comp.pay k (Comp.pure (out b))) U L e :=
  Refines.seq next (((Refines.coin ctl d L safe).call F).restrict_input (fun _ : Unit => old) (fun _ => pre) cost)
    (Refines.ofTriple out k branch unique)

end Refines

namespace Comp

@[simp] theorem coin_value : coin.value = Algorithm.coin := by
  exact (PMF.map_comp ..).trans (PMF.map_id _)

theorem opsLe_coin : coin.OpsLe 1 := by
  simp [OpsLe, coin]

theorem opsLe_pay {α : Type*} {c : Comp α} {K : ℕ} (cost : ℕ) (h : c.OpsLe K) :
    (pay cost c).OpsLe (cost+K) :=
  opsLe_bind (by simp [OpsLe, tick] : (tick cost).OpsLe cost) fun _ _ => h

/-- Each taken edge adds its charge to a body bound, and the exit charge is paid once. -/
theorem opsLe_loop {α : Type*} {guard : α → Bool} {body : α → Comp α} {K : ℕ}
    (edge exitCost fuel : ℕ) (hb : ∀ x, (body x).OpsLe K) (x : α) :
    (loop guard body edge exitCost fuel x).OpsLe (fuel*(K+edge)+exitCost) := by
  induction fuel generalizing x with
  | zero => simpa only [loop, Nat.zero_mul, Nat.zero_add] using opsLe_pay_pure exitCost x
  | succ n ih =>
    rw [loop]
    split
    · have h := opsLe_pay edge (opsLe_bind (hb x) (fun y _ => ih y))
      simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
    · intro z hz
      exact (opsLe_pay_pure exitCost x z hz).trans (Nat.le_add_left ..)

/-- A value law preserved by each supported iteration is the exit law when fuel covers the rank. -/
theorem loop_value_map {α β : Type*} {guard : α → Bool} {body : α → Comp α}
    {valid : α → Prop} (rank : α → ℕ) (out : α → β) (law : α → PMF β)
    (next : ∀ x, valid x → guard x = true → ∀ y ∈ (body x).value.support, valid y ∧ rank y < rank x)
    (step : ∀ x, valid x → guard x = true → (body x).value.bind law = law x)
    (stop : ∀ x, valid x → guard x = false → PMF.pure (out x) = law x)
    (edge exitCost fuel : ℕ) (x : α) (hx : valid x) (enough : rank x ≤ fuel) :
    (loop guard body edge exitCost fuel x).value.map out = law x := by
  induction fuel generalizing x with
  | zero =>
    have off : guard x = false := by
      cases hg : guard x with
      | false => rfl
      | true =>
        obtain ⟨y, hy⟩ := (body x).value.support_nonempty
        have := (next x hx hg y hy).2
        omega
    simpa only [loop, value_pay, value_pure, PMF.pure_map] using stop x hx off
  | succ n ih =>
    cases hg : guard x with
    | false =>
      simpa only [loop, hg, Bool.false_eq_true, ite_false, value_pay, value_pure, PMF.pure_map]
        using stop x hx hg
    | true =>
      simp only [loop, hg, ite_true, value_pay, value_bind, PMF.map_bind]
      rw [← step x hx hg]
      apply bind_congr_support
      intro y hy
      obtain ⟨hyValid, lower⟩ := next x hx hg y hy
      exact ih y hyValid (by omega)
end Comp

end LinftySVP.Layered
