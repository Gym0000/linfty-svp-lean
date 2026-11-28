import LinftySVP.Layered.Impl.Leaf.Charge
import LinftySVP.Layered.Impl.Prime.Iteration

/-! Connect a physical outer countdown to the chronological proposal law.
An interruption stops the loop and is propagated by the frozen model. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.LoopLaw

open Algorithm Structured Model Kit

def remainder {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n)
    (j : ℕ) (out : Answer (List (Vec n))) : Comp (Answer (List (Vec n))) :=
  match out with
  | .ok xs => appendLoop S d c j xs
  | .error e => Comp.pure (.error e)

@[simp] theorem remainder_zero {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n)
    (out : Answer (List (Vec n))) : remainder S d c 0 out = Comp.pure out := by
  cases out <;> rfl

theorem remainder_step {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n)
    (j : ℕ) (xs : List (Vec n)) :
    (appendStep S d c xs).value.bind
        (fun y => (remainder S d c j y).value) =
      (remainder S d c (j+1) (.ok xs)).value := by
  rw [remainder,appendLoop,andThen,Comp.value_bind]
  congr 1
  funext out
  cases out <;> rfl

theorem remainder_leaf {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n) :
    (remainder S d c ⌈proposals d⌉₊ (.ok [])).value = (leaf S d c).value := by
  rw [leaf_eq_appendLoop,Comp.value_pay]
  rfl

structure Program {n : ℕ} (S : ℕ) (d : GridData n) (c : Vec n) (w : Window) (body : Text) (B : ℕ) where
  inv : Memory → Prop
  current : Memory → Answer (List (Vec n))
  read_live : ∀ m, inv m → 0 < m 4 → ∃ xs, current m = .ok xs
  phys : ∀ m, inv m → ∀ xs, current m = .ok xs → 0 < m 4 →
    Prime.Execution w body m B (appendStep S d c xs).value current
      (fun u => inv (u.update ctl 1) ∧ current (u.update ctl 1) = current u ∧
        ((u.update ctl 1) 4).toNat = (match current u with
          | .ok _ => (m 4).toNat-1
          | .error _ => 0))
  closed : ∀ m, inv m → ¬0 < m 4 → inv (m.update ctl 1) ∧ current (m.update ctl 1) = current m
  room : ctl < w.hi
  word : ∀ m, inv m → bits (m 4) ≤ (w.env 0).width

namespace Program

variable {n S : ℕ} {d : GridData n} {c : Vec n} {w : Window} {body : Text} {B : ℕ}
variable (p : Program S d c w body B)

private def one (m : Memory) : PMF (Answer (List (Vec n))) :=
  match p.current m with
  | .ok xs => (appendStep S d c xs).value
  | .error e => PMF.pure (.error e)

private def loop : Prime.Iteration (Answer (List (Vec n))) (Answer (List (Vec n))) w 4 body B where
  inv := p.inv
  outcome := p.one
  read := p.current
  bodyPost m u := p.inv (u.update ctl 1) ∧ p.current (u.update ctl 1) = p.current u ∧
    ((u.update ctl 1) 4).toNat = (match p.current u with
      | .ok _ => (m 4).toNat-1
      | .error _ => 0)
  body m h pos := by
    let xs := (p.read_live m h pos).choose
    have eq := (p.read_live m h pos).choose_spec
    rw [one,eq]
    exact p.phys m h xs eq pos
  final m := (remainder S d c (m 4).toNat (p.current m)).value
  decode := p.current
  post m := p.inv m
  resume m out := (remainder S d c ((m 4).toNat-1) out).value
  progress m h pos u step := by
    refine ⟨step.1,?_,?_⟩
    · change ((u.update ctl 1) 4).toNat < (m 4).toNat
      rw [step.2.2]
      change 0 < m 4 at pos
      cases p.current u <;> simp <;> omega
    · rw [step.2.1,step.2.2]
      cases p.current u <;> rfl
  advance m h pos := by
    obtain ⟨xs,eq⟩ := p.read_live m h pos
    have pf : (m 4).toNat-1+1 = (m 4).toNat := by change 0 < m 4 at pos; omega
    simp only [one,eq]
    rw [remainder_step,pf]
  stop m h off := by
    obtain ⟨keep,out⟩ := p.closed m h off
    change ¬0 < m 4 at off
    rw [show (m 4).toNat = 0 by omega,remainder_zero,out]
    exact ⟨keep,Comp.value_pure _⟩
  bankRoom := p.room
  word := p.word

def execute (m : Memory) (entry : p.inv m) (j : ℕ) (enough : (m 4).toNat ≤ j) :
    Prime.Execution w (.whilePos 4 body) m (j*(B+3)+3)
      (remainder S d c (m 4).toNat (p.current m)).value p.current p.inv :=
  p.loop.execute m entry j enough

end Program
end LinftySVP.Layered.Main.Impl.Leaf.LoopLaw
