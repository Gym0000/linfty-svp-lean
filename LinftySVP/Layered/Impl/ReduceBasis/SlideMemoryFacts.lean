import LinftySVP.Layered.Impl.ReduceBasis.SlideFrameCopyPaid
import LinftySVP.Layered.Impl.ReduceBasis.SlideWire

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

/-- A contiguous set of initialized words. Scalars, frame fields, numerical
planes and durable query vectors use the same read and preservation rules. -/
structure Slice where
  addr : ℕ
  len : ℕ
  value : Fin len → ℤ

def scalar (p : ℕ) (z : ℤ) : Slice := ⟨p,1,fun _ => z⟩
def field (fp slot n : ℕ) := scalar (fp+slot) (n : ℤ)
def reg (i n : ℕ) := scalar i (n : ℤ)
def basis {m d} (p : ℕ) (B : Mat m d) : Slice := ⟨p,2*(m*d),SlideWire.word B⟩
def change {d} (p : ℕ) (U : Change d) := basis p (SlideWire.changeGrid U)
def coeff {d} (p : ℕ) (z : Coeff d) : Slice := ⟨p,d,z⟩

def Slice.Holds (x : Slice) (u : Memory) := SlideInstall.Data x.value x.addr u
def Known : List Slice → Memory → Prop
  | [],_ => True
  | x::xs,u => x.Holds u ∧ Known xs u

@[simp] theorem known_cons (x : Slice) (xs : List Slice) (u : Memory) :
    Known (x::xs) u ↔ x.Holds u ∧ Known xs u := Iff.rfl
@[simp] theorem known_nil (u : Memory) : Known [] u := trivial
@[simp] theorem scalar_holds (p : ℕ) (z : ℤ) (u : Memory) : (scalar p z).Holds u ↔ u p=z := by
  change (∀ i : Fin 1, u (p+i.val)=z) ↔ u p=z
  constructor
  · intro h; exact h 0
  · intro h i; obtain rfl : i=0 := Subsingleton.elim ..; exact h

def Parked (D : Finset ℕ) (x : Slice) : Prop := ∀ i : Fin x.len, x.addr+i.val∉D
def Safe (D : Finset ℕ) (xs : List Slice) : Prop := ∀ x∈xs, Parked D x

def Rule (t : Text) (D : Finset ℕ) (needs gives : List Slice) :=
  SlideSteps.Fragment t D (Known needs) (Known gives)

theorem known_append (xs ys : List Slice) (u : Memory) : Known (xs++ys) u ↔ Known xs u ∧ Known ys u := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append,known_cons,ih,and_assoc]

theorem known_of_mem {xs x u} (h : Known xs u) (mem : x∈xs) : x.Holds u := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl|t
    · exact h.1
    · exact ih h.2 t

theorem known_of_subset {xs ys : List Slice} (sub : ∀ x∈xs, x∈ys) {u} (hy : Known ys u) : Known xs u := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨known_of_mem hy (sub x (by simp)), ih (fun y yy => sub y (by simp [yy]))⟩

theorem transport {xs D u v} (h : Safe D xs) (fr : SameOutside D u v) (hu : Known xs u) : Known xs v := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨fun i => (fr _ (h x (by simp) i)).trans (hu.1 i),ih (fun y hy => h y (by simp [hy])) hu.2⟩

/-- Lift a physical rule into a caller with explicit read-only ranges. The
result includes the new words and all specifically retained words. -/
theorem use {t D E pre post ctx} (f : Rule t D pre post) (keep : List Slice)
    (input : ∀ x∈pre, x∈ctx) (live : ∀ x∈keep, x∈ctx) (safe : Safe D keep)
    (inc : D⊆E) : Rule t E ctx (post++keep) := by
  apply SlideCount.retain (Fragment.weaken f (P' := Known ctx) (fun _ => known_of_subset input) (fun _ => id)) inc
  intro u v hu fr hv
  exact (known_append _ _ _).mpr ⟨hv,transport safe fr (known_of_subset live hu)⟩

/-- A buffer can sit above or below the frame used to address it. -/
structure Apart (fp p n : ℕ) : Prop where
  high : 257<p
  separated : p+n ≤ fp ∨ fp+SlideCalls.frameWords ≤ p

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
