import LinftySVP.Layered.Impl.ReduceBasis.ArrayFor
import LinftySVP.Layered.Impl.ReduceBasis.ArrayDot
import LinftySVP.Layered.Proofs.C5.Arithmetic

/-! Row-major input and GS arrays, a vector of squared lengths, a residual
vector and two scalar pairs. Every scalar is stored as consecutive canonical
numerator and positive denominator words. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Gram
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

inductive Key (m d : ℕ)
  | basis (r : Fin m) (j : Fin d)
  | star (r : Fin m) (j : Fin d)
  | square (j : Fin d)
  | residual (r : Fin m)
  | ratio
  | product
  deriving DecidableEq

def baseG (p m d : ℕ) := p+2*(m*d)
def baseS (p m d : ℕ) := baseG p m d+2*(m*d)
def baseV (p m d : ℕ) := baseS p m d+2*d
def baseQ (p m d : ℕ) := baseV p m d+2*m
def baseT (p m d : ℕ) := baseQ p m d+2
def limit (p m d : ℕ) := baseT p m d+2

def offset {m d} : Key m d → ℕ
  | .basis r j => r.val*d+j.val
  | .star r j => m*d+(r.val*d+j.val)
  | .square j => 2*(m*d)+j.val
  | .residual r => 2*(m*d)+d+r.val
  | .ratio => 2*(m*d)+d+m
  | .product => 2*(m*d)+d+m+1

private theorem index_lt {m d} (r : Fin m) (j : Fin d) : r.val*d+j.val < m*d := by
  have := Nat.mul_le_mul_right d r.isLt
  rw [Nat.succ_mul] at this; have := j.isLt; omega

private theorem index_inj {m d} {r s : Fin m} {i j : Fin d} (e : r.val*d+i.val=s.val*d+j.val) :
    r=s ∧ i=j := by
  have hd : 0<d := Nat.zero_lt_of_lt i.isLt
  have z : d*r.val+i.val=d*s.val+j.val := by simpa only [Nat.mul_comm d] using e
  have f := congrArg (· / d) z
  simp [Nat.mul_add_div hd,Nat.div_eq_of_lt i.isLt,Nat.div_eq_of_lt j.isLt] at f
  exact ⟨Fin.ext f,Fin.ext (by rw [f] at e; omega)⟩

theorem offset_injective {m d} : Function.Injective (@offset m d) := by
  intro x y eq
  have limited (k : Key m d) : (match k with | .basis r j | .star r j => r.val*d+j.val < m*d | _ => True) := by
    cases k <;> first | exact index_lt _ _ | trivial
  have hx := limited x; have hy := limited y
  cases x <;> cases y <;> simp only [offset,Nat.add_left_cancel_iff] at eq <;> dsimp only at hx hy
  all_goals first
    | rfl
    | obtain ⟨rfl,rfl⟩ := index_inj eq; rfl
    | exact congrArg _ (Fin.ext eq)
    | omega

def layout (p m d : ℕ) (hp : 257 < p) (bg : Store := fun _ => none) : Layout (Key m d) where
  background := bg
  addr k := p+2*offset k
  above k := by omega
  apart := by
    intro a b ne
    have e : offset a ≠ offset b := fun h => ne (offset_injective h)
    omega

/-- Ports are numbered relative to register 160. -/
def headers (p m d : ℕ) : Headers := fun i => match i.val with
  | 0 => some m | 1 => some d | 2 => some (2*d : ℕ) | 3 => some 0
  | 4 => some p | 5 => some (baseG p m d) | 6 => some (baseS p m d)
  | 7 => some (baseV p m d) | 8 => some (baseQ p m d) | 9 => some (baseT p m d)
  | 10 => some 2 | _ => none

def basisCol (j : Port) : Column := ⟨4,2,j⟩
def gsCol (j : Port) : Column := ⟨5,2,j⟩
def resCol : Column := ⟨7,10,3⟩
def elem (v : Column) (r : Port) : Entry := ⟨v.base,v.stride,r,v.col⟩
def sqCell (j : Port) : Entry := ⟨6,3,3,j⟩
def ratioCell : Entry := ⟨8,3,3,3⟩
def productCell : Entry := ⟨9,3,3,3⟩

structure Data (m d : ℕ) where
  basis : Mat m d
  star : Fin d → Fin m → Option ℚ
  square : Fin d → Option ℚ
  residual : Fin m → Option ℚ
  ratio : Option ℚ := none
  product : Option ℚ := none

def Data.grid {m d} (a : Data m d) : Grid (Key m d)
  | .basis r j => some (a.basis r j)
  | .star r j => a.star j r
  | .square j => a.square j
  | .residual r => a.residual r
  | .ratio => a.ratio
  | .product => a.product

def Data.start {m d} (B : Mat m d) : Data m d := ⟨B,fun _ _ => none,fun _ => none,fun _ => none,none,none⟩

theorem grid_le {K} {a b : Grid K} (l : Layout K) (h : Headers)
    (sub : ∀ k q, a k=some q → b k=some q) : Included (l.store h a) (l.store h b) := by
  classical
  intro i z hz
  by_cases ex : ∃ f, l.physical f=i
  · obtain ⟨f,rfl⟩ := ex; rw [l.get] at hz ⊢
    cases f with
    | port p => exact hz
    | num k | den k =>
      cases ha : a k with
      | none => simp [fieldValue,ha] at hz
      | some q => simpa [fieldValue,ha,sub k q ha] using hz
  · simpa [Layout.store,ex] using hz

end LinftySVP.Layered.Main.Impl.ReduceBasis.Gram
