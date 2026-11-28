import LinftySVP.Layered.Impl.ReduceBasis.MVExactCopyV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.RegisterBounds
open Algorithm Structured Kit ArrayKernel

inductive Bound | nonneg | positive | address | atMostOne
  deriving DecidableEq, Repr, Inhabited

def Bound.holds : Bound → ℤ → Prop
  | .nonneg, z => 0 ≤ z
  | .positive, z => 1 ≤ z
  | .address, z => 258 ≤ z
  | .atMostOne, z => z ≤ 1

abbrev Value := Bound → Bool
def Valid (v : Value) (z : ℤ) := ∀ b, v b = true → b.holds z
def blank : Value := fun _ => false
def literal (z : ℤ) : Value
  | .nonneg => decide (0 ≤ z)
  | .positive => decide (1 ≤ z)
  | .address => decide (258 ≤ z)
  | .atMostOne => decide (z ≤ 1)

def plus (a b : Value) : Value
  | .nonneg => a .nonneg && b .nonneg
  | .positive => a .positive && b .nonneg || a .nonneg && b .positive
  | .address => a .address && b .nonneg || a .nonneg && b .address
  | .atMostOne => false

def minus (a b : Value) : Value
  | .nonneg => a .positive && b .atMostOne
  | _ => false

def times (a b : Value) : Value
  | .nonneg => a .nonneg && b .nonneg
  | .positive => a .positive && b .positive
  | .address => a .address && b .positive || a .positive && b .address
  | .atMostOne => false

theorem blank_valid (z : ℤ) : Valid blank z := by intro b h; contradiction
theorem literal_valid (z : ℤ) : Valid (literal z) z := by
  intro b h; cases b <;> simpa [literal,Bound.holds] using h

theorem plus_valid {a b x y} (hx : Valid a x) (hy : Valid b y) : Valid (plus a b) (x+y) := by
  intro k hk
  cases k <;> simp [plus,Bound.holds] at hk ⊢
  · exact add_nonneg (hx _ hk.1) (hy _ hk.2)
  all_goals rcases hk with ⟨l,r⟩|⟨l,r⟩ <;>
    have h₁ := hx _ l <;> have h₂ := hy _ r <;> simp [Bound.holds] at h₁ h₂ <;> omega

theorem minus_valid {a b x y} (hx : Valid a x) (hy : Valid b y) : Valid (minus a b) (x-y) := by
  intro k hk
  cases k <;> simp [minus,Bound.holds] at hk ⊢
  have h₁ : 1≤x := hx _ hk.1
  have h₂ : y≤1 := hy _ hk.2
  omega

theorem times_valid {a b x y} (hx : Valid a x) (hy : Valid b y) : Valid (times a b) (x*y) := by
  intro k hk
  cases k <;> simp [times,Bound.holds] at hk ⊢
  · exact mul_nonneg (hx _ hk.1) (hy _ hk.2)
  · have h₁ : 1≤x := hx _ hk.1
    simpa using mul_le_mul h₁ (hy _ hk.2) (by decide : (0:ℤ)≤1) (by omega)
  · rcases hk with ⟨l,r⟩|⟨l,r⟩
    · have h₁ : 258≤x := hx _ l
      simpa using mul_le_mul h₁ (hy _ r) (by decide : (0:ℤ)≤1) (by omega)
    · have h₁ : 1≤x := hx _ l
      simpa using mul_le_mul h₁ (hy _ r) (by decide : (0:ℤ)≤258) (by omega)

/-- One bit per register in each of the four sets of proved bounds. -/
structure Facts where
  nonneg : ℕ := 0
  positive : ℕ := 0
  address : ℕ := 0
  atMostOne : ℕ := 0
  deriving Repr, Inhabited, DecidableEq

def Facts.mask (s : Facts) : Bound → ℕ
  | .nonneg => s.nonneg | .positive => s.positive | .address => s.address | .atMostOne => s.atMostOne

def Facts.ofMask (f : Bound → ℕ) : Facts := ⟨f .nonneg,f .positive,f .address,f .atMostOne⟩
@[simp] theorem Facts.mask_ofMask (f : Bound → ℕ) (k : Bound) : (ofMask f).mask k=f k := by cases k <;> rfl
def Facts.get (s : Facts) (i : ℕ) : Value := fun k => (s.mask k).testBit i
def Facts.Holds (s : Facts) (u : Memory) := ∀ i, i≤256 → Valid (s.get i) (u i)

def changeBit (n i : ℕ) (v : Bool) :=
  if v then n ||| 2^i else n ^^^ (n &&& 2^i)

theorem changeBit_test (n i j : ℕ) (v : Bool) :
    (changeBit n i v).testBit j = if j=i then v else n.testBit j := by
  cases v <;> by_cases eq : i=j
  all_goals first | subst j; simp [changeBit,Nat.testBit_xor]
                  | simp [changeBit,eq,Ne.symm eq,Nat.testBit_xor]

def Facts.set (s : Facts) (i : ℕ) (v : Value) := ofMask fun k => changeBit (s.mask k) i (v k)

theorem Facts.write {s u} (h : Facts.Holds s u) (i : ℕ) {v z} (valid : Valid v z) :
    (s.set i v).Holds (u.update i z) := by
  intro j hj k hit
  simp only [set,get,mask_ofMask,changeBit_test] at hit
  by_cases eq : j=i
  · subst j; simpa using valid k (by simpa using hit)
  · simpa [Finsupp.update_apply,eq] using h j hj k (by simpa [get,eq] using hit)

def Facts.onPositive (s : Facts) (i : ℕ) := s.set i fun k =>
  match k with | .nonneg | .positive => true | k => s.get i k

theorem Facts.positive_holds {s u} (h : Facts.Holds s u) {i} (hi : i≤256) (pos : 0<u i) : (s.onPositive i).Holds u := by
  have write := Facts.write h i (v := fun k => match k with
      | .nonneg | .positive => true | k => s.get i k) (z := u i) (by
    intro k hk
    cases k with
    | nonneg => exact pos.le
    | positive => exact pos
    | address => exact h i hi _ hk
    | atMostOne => exact h i hi _ hk)
  simpa [onPositive] using write

def Facts.meet (a b : Facts) := ofMask fun k => a.mask k &&& b.mask k
def Facts.supplies (a b : Facts) := a.meet b == b

theorem Facts.weaken {a b : Facts} {u} (h : a.Holds u) (enough : a.supplies b=true) : b.Holds u := by
  intro i hi k hk
  apply h i hi k
  change (b.mask k).testBit i=true at hk
  simpa [Facts.meet,Facts.get,Nat.testBit_and,hk] using (congrArg (fun s : Facts => s.get i k) (beq_iff_eq.mp enough))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.RegisterBounds
