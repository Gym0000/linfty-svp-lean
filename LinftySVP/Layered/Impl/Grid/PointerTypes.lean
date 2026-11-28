import LinftySVP.Layered.Impl.Grid.MatrixCore
import LinftySVP.Algorithm.W06PlacedRun

/-! Data registers have the same integer value after heap relocation. A
pointer designates the corresponding heap cell in each run. In particular
multiplication, Euclidean division and remainder only consume data. -/
namespace LinftySVP.Layered.Main.Impl.Grid.PointerTypes
open Algorithm Structured

inductive Kind where
  | unknown | word | natural | positive | zero | pointer
  deriving DecidableEq, Repr, Inhabited

def Kind.number : Kind → Bool
  | .word | .natural | .positive | .zero => true
  | _ => false

def Kind.nonnegative : Kind → Bool
  | .natural | .positive | .zero => true
  | _ => false

def Kind.satisfies (source wanted : Kind) : Bool :=
  match wanted with
  | .unknown => true
  | .word => source.number
  | .natural => source.nonnegative
  | _ => source==wanted

def Kind.Rel (k : Kind) (shift : ℕ) (lo hi : ℤ) : Prop :=
  match k with
  | .unknown => True
  | .word => hi=lo
  | .natural => hi=lo ∧ 0 ≤ lo
  | .positive => hi=lo ∧ 0 < lo
  | .zero => hi=lo ∧ lo=0
  | .pointer => hi=lo+shift ∧ 257 ≤ lo

theorem Kind.weaken {a b : Kind} {d x y} (sub : a.satisfies b=true) (h : a.Rel d x y) :
    b.Rel d x y := by
  cases a <;> cases b <;> simp_all [Kind.satisfies,Kind.Rel,Kind.number,Kind.nonnegative] <;> omega

theorem Kind.same {a : Kind} {d x y} (numeric : a.number=true) (h : a.Rel d x y) : y=x := by
  cases a <;> simp_all [Kind.number,Kind.Rel]

theorem Kind.nat {a : Kind} {d x y} (num : a.nonnegative=true) (h : a.Rel d x y) :
    y=x ∧ 0 ≤ x := by
  cases a <;> simp_all [Kind.nonnegative,Kind.Rel] <;> omega

theorem Kind.sign {a : Kind} {d x y} (known : a ≠ .unknown) (h : a.Rel d x y) : (0 < y ↔ 0 < x) := by
  cases a <;> simp_all [Kind.Rel] <;> omega

theorem Kind.bits_le {a : Kind} {d x y} (known : a ≠ .unknown) (h : a.Rel d x y) :
    bits y ≤ bits x+d.size+1 := by
  cases a <;> simp_all [Kind.Rel]
  all_goals first | omega | skip
  have b := Nat.size_le_size (Int.natAbs_add_le x (d:ℤ))
  simp only [Int.natAbs_natCast] at b
  exact b.trans (Implementation.MatrixParsing.addressBits_add_le ..)

abbrev Env := List (ℕ × Kind)

def get : Env → ℕ → Kind
  | [], _ => .unknown
  | (i,k)::xs, r => if r=i then k else get xs r

def restricts (a b : Env) : Bool := b.all fun e => (get a e.1).satisfies e.2

structure Rep (shift : ℕ) (env : Env) (lo hi : Memory) : Prop where
  reg : ∀ i < 257, (get env i).Rel shift (lo i) (hi i)
  heap : ∀ i, 257 ≤ i → hi (i+shift)=lo i

private theorem covers {a b : Env} (ok : restricts a b=true) (i : ℕ) : (get a i).satisfies (get b i)=true := by
  induction b with
  | nil => rfl
  | cons e es ih =>
    change ((get a e.1).satisfies e.2 && restricts a es)=true at ok
    simp only [Bool.and_eq_true] at ok
    have h := ok
    by_cases eq : i=e.1
    · subst i; simpa [get] using h.1
    · simpa [get,eq] using ih h.2

theorem Rep.restrict {d a b l h} (v : Rep d a l h) (c : restricts a b=true) : Rep d b l h :=
  ⟨fun i hi => Kind.weaken (covers c i) (v.reg i hi),v.heap⟩

theorem Rep.write {d a l h j k x y} (v : Rep d a l h) (small : j < 257)
    (val : Kind.Rel k d x y) : Rep d ((j,k)::a) (l.update j x) (h.update j y) := by
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · by_cases eq : i=j
    · subst i; simpa [get,Finsupp.update_apply] using val
    · simpa [get,Finsupp.update_apply,eq] using v.reg i hi
  · simpa [Finsupp.update_apply,show i≠j by omega,show i+d≠j by omega] using v.heap i hi

theorem Rep.store {d a l h p x} (v : Rep d a l h) (high : 257 ≤ p) :
    Rep d a (l.update p x) (h.update (p+d) x) := by
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · simpa [Finsupp.update_apply,show i≠p by omega,show i≠p+d by omega] using v.reg i hi
  · by_cases eq : i=p
    · subst i; simp
    · simpa [Finsupp.update_apply,eq] using v.heap i hi

inductive Bin | add | sub | mul | div | mod deriving DecidableEq,Repr

def Bin.eval : Bin → ℤ → ℤ → ℤ
  | .add => (·+·) | .sub => (·-·) | .mul => (·*·) | .div => (·/·) | .mod => (·%·)

def Bin.result (op : Bin) (a b : Kind) : Option Kind :=
  if op == .add && ((a == .pointer && b.nonnegative) || (b == .pointer && a.nonnegative)) then some .pointer
  else if a.number && b.number then
    if (op == .add || op == .mul) && a.nonnegative && b.nonnegative then some .natural else some .word
  else none

theorem Bin.correct {op : Bin} {a b k : Kind} {d x X y Y}
    (ok : op.result a b=some k) (lx : a.Rel d x X) (ly : b.Rel d y Y) :
    k.Rel d (op.eval x y) (op.eval X Y) := by
  unfold Bin.result at ok
  split at ok
  next h =>
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at h
    obtain ⟨rfl,h⟩ := h
    cases ok
    rcases h with ⟨rfl,hn⟩ | ⟨rfl,hn⟩
    · obtain ⟨ex,bound⟩ := lx
      obtain ⟨ey,pos⟩ := Kind.nat hn ly
      change X+Y=x+y+d ∧ 257 ≤ x+y
      omega
    · obtain ⟨ey,bound⟩ := ly
      obtain ⟨ex,pos⟩ := Kind.nat hn lx
      change X+Y=x+y+d ∧ 257 ≤ x+y
      omega
  next =>
    split at ok
    next hn =>
      simp only [Bool.and_eq_true] at hn
      obtain ⟨na,nb⟩ := hn
      obtain rfl := Kind.same na lx
      obtain rfl := Kind.same nb ly
      split at ok
      next nat =>
        cases ok
        simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at nat
        obtain ⟨⟨h,n1⟩,n2⟩ := nat
        have pa := (Kind.nat n1 lx).2
        have pb := (Kind.nat n2 ly).2
        rcases h with rfl | rfl
        · exact ⟨rfl,add_nonneg pa pb⟩
        · exact ⟨rfl,mul_nonneg pa pb⟩
      next => cases ok; rfl
    next => cases ok

def lit (z : ℤ) : Kind := if z=0 then .zero else if 0 < z then .positive else .word
theorem lit_rel (z : ℤ) (d : ℕ) : (lit z).Rel d z z := by
  unfold lit
  split
  next eq => exact ⟨rfl,eq⟩
  next => split
          next pos => exact ⟨rfl,pos⟩
          next => rfl

end LinftySVP.Layered.Main.Impl.Grid.PointerTypes
