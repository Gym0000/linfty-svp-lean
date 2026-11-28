import LinftySVP.Layered.Impl.ReduceBasis.MVExactFrameLookupV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitRanges
open Algorithm Structured Kit ArrayKernel RegisterBounds

/-- The extra address bit records a pointer at or above the first scratch word
of the particular install. The original address bit still means at least 258. -/
structure Marks where
  core : Facts := {}
  scratch : ℕ := 0
  deriving Inhabited, DecidableEq, Lean.ToExpr

abbrev Mark := Value × Bool
def Marks.get (s : Marks) (k : ℕ) : Mark := (s.core.get k,s.scratch.testBit k)
def Marks.set (s : Marks) (k : ℕ) (v : Mark) : Marks :=
  ⟨s.core.set k v.1,changeBit s.scratch k v.2⟩
def Marks.meet (x y : Marks) : Marks := ⟨x.core.meet y.core,x.scratch &&& y.scratch⟩
def Marks.supplies (x y : Marks) := x.meet y == y
def ValidMark (floor : ℕ) (v : Mark) (z : ℤ) := Valid v.1 z ∧ (v.2=true → (floor:ℤ)≤z)
def unmarked : Mark := (blank,false)
def lit (z : ℤ) : Mark := (literal z,false)
def sum (x y : Mark) : Mark :=
  (plus x.1 y.1,x.2 && y.1 .nonneg || x.1 .nonneg && y.2)
def product (x y : Mark) : Mark :=
  (RegisterBounds.times x.1 y.1,x.2 && y.1 .positive || x.1 .positive && y.2)
def diff (x y : Mark) : Mark := (minus x.1 y.1,false)

theorem valid_empty (f z) : ValidMark f unmarked z := ⟨blank_valid z,by simp [unmarked]⟩
theorem valid_lit (f z) : ValidMark f (lit z) z := ⟨literal_valid z,by simp [lit]⟩
theorem valid_sum {f x y a b} (hx : ValidMark f x a) (hy : ValidMark f y b) : ValidMark f (sum x y) (a+b) := by
  refine ⟨plus_valid hx.1 hy.1,?_⟩
  simp only [sum,Bool.or_eq_true,Bool.and_eq_true]
  rintro (⟨s,n⟩|⟨n,s⟩)
  · exact (hx.2 s).trans (le_add_of_nonneg_right (hy.1 .nonneg n))
  · exact (hy.2 s).trans (le_add_of_nonneg_left (hx.1 .nonneg n))
theorem valid_product {f x y a b} (hx : ValidMark f x a) (hy : ValidMark f y b) : ValidMark f (product x y) (a*b) := by
  refine ⟨times_valid hx.1 hy.1,?_⟩
  simp only [product,Bool.or_eq_true,Bool.and_eq_true]
  rintro (⟨s,n⟩|⟨n,s⟩)
  · have min := hx.2 s
    exact min.trans (le_mul_of_one_le_right (Int.natCast_nonneg f |>.trans min) (hy.1 .positive n))
  · have min := hy.2 s
    exact min.trans (le_mul_of_one_le_left (Int.natCast_nonneg f |>.trans min) (hx.1 .positive n))
theorem valid_diff {f x y a b} (hx : ValidMark f x a) (hy : ValidMark f y b) : ValidMark f (diff x y) (a-b) :=
  ⟨minus_valid hx.1 hy.1,by simp [diff]⟩

/-- Virtual indices 0 to 256 name real registers. The next eighty indices
name the eighty live child-frame fields, at the actual frame address. -/
def loc (fp i : ℕ) := if i≤256 then i else fp+(i-257)
def Holds (fp : ℕ) (s : Marks) (u : Memory) :=
  ∀ i, i<337 → ValidMark (fp+96) (s.get i) (u (loc fp i))
def Marks.weaken {fp s t u} (h : Holds fp s u) (ok : s.supplies t=true) : Holds fp t u := by
  have eq : s.meet t=t := beq_iff_eq.mp ok
  intro i hi
  have hv := h i hi
  refine ⟨fun b hit => hv.1 b ?_,fun hit => hv.2 ?_⟩
  · have e := congrArg (fun m : Marks => ((m.get i).1 b)) eq
    change (t.core.mask b).testBit i=true at hit
    simpa [Marks.meet,Marks.get,Facts.meet,Facts.get,Nat.testBit_and,hit] using e
  · have e := congrArg (fun m : Marks => (m.get i).2) eq
    change t.scratch.testBit i=true at hit
    simpa [Marks.meet,Marks.get,Nat.testBit_and,hit] using e

theorem loc_inj {fp i j : ℕ} (high : 257<fp) : loc fp i=loc fp j ↔ i=j := by
  unfold loc; split <;> split <;> omega

theorem store_mark {fp s u} (high : 257<fp) (h : Holds fp s u) (k : ℕ) {v z}
    (value : ValidMark (fp+96) v z) : Holds fp (s.set k v) (u.update (loc fp k) z) := by
  intro i hi
  have eq : (s.set k v).get i=if i=k then v else s.get i := by
    apply Prod.ext
    · funext b; split <;> simp_all [Marks.get,Marks.set,Facts.get,Facts.set,changeBit_test]
    · split <;> simp_all [Marks.get,Marks.set,changeBit_test]
  rw [eq]; by_cases e : i=k
  · subst i; simpa using value
  · simpa [e,Finsupp.update_apply,(loc_inj high).not.mpr e] using h i hi

theorem keep_mark {fp s u i z} (h : Holds fp s u) (away : ∀ k, k<337 → loc fp k≠i) :
    Holds fp s (u.update i z) := by
  intro k hk; simpa [Finsupp.update_apply,away k hk] using h k hk

def onPos (s : Marks) (k : ℕ) := {s with core := s.core.onPositive k}

theorem trueBranch {fp s u k} (h : Holds fp s u) (pos : 0<u (loc fp k)) : Holds fp (onPos s k) u := by
  intro i hi
  have hv := h i hi
  refine ⟨?_,hv.2⟩
  intro b hit
  change (((s.core.onPositive k).get i) b)=true at hit
  simp only [Facts.onPositive,Facts.set,Facts.get,Facts.mask_ofMask,changeBit_test] at hit
  by_cases eq : i=k
  · subst i
    cases b <;> first | exact pos.le | exact pos | exact hv.1 _ (by simpa [Marks.get,Facts.get] using hit)
  · exact hv.1 b (by simpa [Marks.get,Facts.get,eq] using hit)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitRanges
