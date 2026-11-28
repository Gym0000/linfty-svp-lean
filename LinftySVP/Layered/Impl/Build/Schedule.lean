import LinftySVP.Layered.Impl.Build.Machine

/-! Remaining work of a DFS activation, including the deferred right calls and merges. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit Compose

def frameWords (x : Ctx) := (4*x.a.n+16)*Lcap x.a.n
def fee (x : Ctx) := 8*unit x + 64*frameWords x + 100

private theorem fee_budget (x : Ctx) : 3*fee x ≤ packetGlue x.a.n x.a.S := by
  have big : 500 ≤ overhead x.a.n x.a.S := by
    change 500 ≤ 10^60*(x.a.n+x.a.S+1)^128
    exact (by decide : 500 ≤ 10^60).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have groups : 1 ≤ frameWords x :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega)
      (Nat.ne_of_gt (Implementation.ClosureThreshold.Lmax_pos _)))
  have cover := Nat.mul_le_mul_left (frameWords x) big
  have div := Nat.div_mul_le_self (overhead x.a.n x.a.S) 64
  change 3*(8*(overhead x.a.n x.a.S/64)+64*frameWords x+100) ≤
    overhead x.a.n x.a.S+frameWords x*overhead x.a.n x.a.S
  omega

def chargedBuild (x : Ctx) : ℕ → Vec x.a.n → Comp (Answer (List (Vec x.a.n)))
  | 0, c => Comp.pay (fee x) (leaf x.a.S x.d c)
  | k+1, c => Comp.pay (fee x) <| andThen (shift x.a.S x.d) fun v =>
      andThen (chargedBuild x k v) fun xs =>
      andThen (chargedBuild x k (reduceCoset x.basis (v-c))) fun ys =>
      Comp.pay (fee x) (merge x.a.S x.d (treeDepth x.a.n-(k+1)) xs ys)

private theorem reserve_andThen {α β : Type} {a a' : Comp (Answer α)}
    {f f' : α → Comp (Answer β)} {k : ℕ} (ha : Dom a a')
    (hf : ∀ v, Dom (f v) (Comp.pay k (f' v))) :
    Dom (andThen a f) (Comp.pay k (andThen a' f')) := by
  unfold andThen
  rw [← bind_pay]
  apply ha.bind
  rintro (e|v) _
  · simpa only [pay_zero] using (Dom.refl (Comp.pure (Except.error e : Answer β))).pay (Nat.zero_le k)
  · exact hf v

theorem charged_budget (x : Ctx) (k : ℕ) (c : Vec x.a.n) {extra : ℕ} (pre : extra ≤ fee x) :
    Dom (Comp.pay extra (chargedBuild x k c)) (build x.a.S x.d k c) := by
  induction k generalizing c extra with
  | zero =>
    simp only [chargedBuild,build,Comp.pay_pay]
    exact (Dom.refl _).pay (by have := fee_budget x; omega)
  | succ k ih =>
    have sub (v) : Dom (chargedBuild x k v) (build x.a.S x.d k v) := by
      simpa only [pay_zero] using ih v (extra := 0) (Nat.zero_le _)
    simp only [chargedBuild,build,Comp.pay_pay]
    apply Dom.trans (Dom.pay (le_refl (extra + fee x)) (reserve_andThen (Dom.refl _) (fun v =>
      reserve_andThen (sub v) (fun xs => reserve_andThen (sub _) (fun ys => Dom.refl _)))))
    rw [Comp.pay_pay]
    exact (Dom.refl _).pay (by have := fee_budget x; omega)

abbrev resultWords {n : ℕ} := answerWords (listWords (n := n))

def finish (x : Ctx) (k : ℕ) : List (Susp x.a.n) → Answer (List (Vec x.a.n)) → Comp (List ℤ)
  | [], res => Comp.pure (resultWords res)
  | _ :: _, .error e => Comp.pure (resultWords (n := x.a.n) (.error e))
  | ⟨p,v,none⟩::rest, .ok xs => (chargedBuild x k (reduceCoset x.basis (v-p))).bind fun
    | .error e => Comp.pure (resultWords (n := x.a.n) (.error e))
    | .ok ys => (Comp.pay (fee x) (merge x.a.S x.d (treeDepth x.a.n-(k+1)) xs ys)).bind
        (finish x (k+1) rest)
  | ⟨_,_,some xs⟩::rest, .ok ys =>
    (Comp.pay (fee x) (merge x.a.S x.d (treeDepth x.a.n-(k+1)) xs ys)).bind (finish x (k+1) rest)

def pending (x : Ctx) (σ : Node x.a.n) : Comp (List ℤ) :=
  (match σ.top with
   | .leaf => Comp.pay (fee x) (leaf x.a.S x.d σ.c)
   | .fresh => chargedBuild x σ.level σ.c
   | .merge xs ys => Comp.pay (fee x) (merge x.a.S x.d (treeDepth x.a.n-σ.level) xs ys)).bind
    (finish x σ.level σ.ctx)

def remaining (x : Ctx) : Outcome x.a.n → Comp (List ℤ)
  | .next σ => pending x σ
  | .done out => Comp.pure out

theorem pending_entry (x : Ctx) (k c fs) :
    pending x ⟨k,c,entryTop _ k,fs⟩ = (chargedBuild x k c).bind (finish x k fs) := by
  cases k <;> simp [pending,entryTop,chargedBuild]

private theorem finish_error (x : Ctx) (k fs e) :
    finish x k fs (.error e) = Comp.pure (resultWords (n := x.a.n) (.error e)) := by
  cases fs <;> rfl

theorem deliver_finish (x : Ctx) (k xs fs) :
    remaining x (deliver x.basis k xs fs) = finish x k fs (.ok xs) := by
  cases fs with
  | nil => rfl
  | cons f rest =>
    obtain ⟨p,v,l⟩ := f
    cases l with
    | some ys => rfl
    | none =>
      change pending x _ = _
      rw [pending_entry]
      apply congrArg (chargedBuild x k (reduceCoset x.basis (v-p))).bind
      funext ans
      cases ans <;> rfl

theorem after_list_finish (x : Ctx) (σ : Node x.a.n) (res) :
    remaining x (afterList x σ res) = finish x σ.level σ.ctx res := by
  cases res with
  | ok xs => exact deliver_finish .. 
  | error e => exact (finish_error ..).symm

theorem pending_leaf (x : Ctx) (σ : Node x.a.n) (top : σ.top = .leaf) :
    pending x σ = Comp.pay (fee x) ((leaf x.a.S x.d σ.c).bind fun res => remaining x (afterList x σ res)) := by
  simp only [pending,top,pay_bind,after_list_finish]

theorem pending_merge (x : Ctx) (σ : Node x.a.n) (xs ys) (top : σ.top = .merge xs ys) :
    pending x σ = Comp.pay (fee x) ((merge x.a.S x.d (treeDepth x.a.n-σ.level) xs ys).bind
      fun res => remaining x (afterList x σ res)) := by
  simp only [pending,top,pay_bind,after_list_finish]

theorem pending_shift (x : Ctx) (σ : Node x.a.n) (good : σ.Good x) (top : σ.top = .fresh) :
    pending x σ = Comp.pay (fee x) ((shift x.a.S x.d).bind fun res => remaining x (afterOffset x σ res)) := by
  have pos := good.top; rw [top] at pos
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  simp only [pending,top,hk,chargedBuild,pay_bind,andThen,Comp.bind_assoc]
  congr 1
  apply congrArg (shift x.a.S x.d).bind
  funext ans
  cases ans with
  | error e => simp only [Comp.pure_bind,finish_error]; rfl
  | ok v =>
    change _ = pending x _
    rw [hk,Nat.succ_sub_one,pending_entry]
    simp only [Comp.bind_assoc]
    apply congrArg (chargedBuild x k v).bind
    funext l
    cases l with
    | error e => simp only [Comp.pure_bind,finish_error]
    | ok xs =>
      change _ = (chargedBuild x k (reduceCoset x.basis (v-σ.c))).bind _
      rw [Comp.bind_assoc]
      apply congrArg (chargedBuild x k (reduceCoset x.basis (v-σ.c))).bind
      funext right
      cases right <;> simp [finish_error]

end LinftySVP.Layered.Main.Impl.Build
