import LinftySVP.Layered.Impl.ReduceBasis.ArrayAccess

/-! Physical separation for a family of canonical rational cells and the
caller register file. Keys may be dependent matrix indices, including
different shapes for input, GS, square-norm and working arrays. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

structure Layout (K : Type) where
  addr : K → ℕ
  above : ∀ k, 257 < addr k
  apart : ∀ {a b}, a ≠ b → addr a+1 < addr b ∨ addr b+1 < addr a
  background : Store := fun _ => none

abbrev Headers := Port → Option ℤ
abbrev Grid (K : Type) := K → Option ℚ

inductive Field (K : Type)
  | port (i : Port)
  | num (k : K)
  | den (k : K)

def Layout.physical {K} (l : Layout K) : Field K → ℕ
  | .port p => p.reg.val
  | .num k => l.addr k
  | .den k => l.addr k+1

theorem Layout.injective {K} (l : Layout K) : Function.Injective l.physical := by
  rintro (p|a|a) (q|b|b) h
  case port.port => have := Nat.add_left_cancel (show 160+p.val=160+q.val from h)
                    exact congrArg Field.port (Fin.ext this)
  all_goals simp only [Layout.physical] at h
  all_goals first
    | have h₁ := p.reg.isLt; have h₂ := l.above b; omega
    | have h₁ := q.reg.isLt; have h₂ := l.above a; omega
    | by_cases e : a=b
      · subst b; first | rfl | omega
      · have := l.apart e; omega

theorem Layout.isPublic {K} (l : Layout K) (f : Field K) : Public (l.physical f) := by
  cases f with
  | port p => exact p.public
  | num k => have := l.above k; simp [Public,temps,physical,show ctl=256 from rfl]; omega
  | den k => have := l.above k; simp [Public,temps,physical,show ctl=256 from rfl]; omega

def fieldValue {K} (h : Headers) (a : Grid K) : Field K → Option ℤ
  | .port p => h p
  | .num k => (a k).map Rat.num
  | .den k => (a k).map fun q => (q.den : ℤ)

noncomputable def Layout.store {K} (l : Layout K) (h : Headers) (a : Grid K) : Store := by
  classical
  exact fun i => if e : ∃ f, l.physical f=i then fieldValue h a e.choose else finish l.background i

theorem Layout.get {K} (l : Layout K) (h : Headers) (a : Grid K) (f : Field K) :
    l.store h a (l.physical f)=fieldValue h a f := by
  classical
  have e : ∃ g, l.physical g=l.physical f := ⟨f,rfl⟩
  simp only [store,dif_pos e,l.injective e.choose_spec]

@[simp] theorem Layout.port {K} (l : Layout K) (h : Headers) (a : Grid K) (p : Port) :
    l.store h a p.reg.val=h p := l.get h a (.port p)

theorem Layout.known {K} (l : Layout K) (h : Headers) {a : Grid K} {k : K} {x : ℚ} (hx : a k=some x) :
    Known (l.store h a) (l.addr k) x := by
  exact ⟨(l.get h a (.num k)).trans (by simp [fieldValue,hx]),
    (l.get h a (.den k)).trans (by simp [fieldValue,hx])⟩

theorem Layout.publicStore {K} (l : Layout K) (h : Headers) (a : Grid K) : PublicStore (l.store h a) := by
  intro i hi; classical
  have no : ¬∃ f, l.physical f=i := by rintro ⟨f,rfl⟩; exact l.isPublic f hi
  simp [store,no,ArrayKernel.finish,hi]

theorem Layout.finish {K} (l : Layout K) (h : Headers) (a : Grid K) :
    finish (l.store h a)=l.store h a := by
  funext i; by_cases e : i∈temps <;> simp [ArrayKernel.finish,e,l.publicStore h a i]

theorem Layout.set {K} [DecidableEq K] (l : Layout K) (h : Headers) (a : Grid K) (k : K) (q : ℚ) :
    l.store h (Function.update a k (some q))=putPair (l.store h a) (l.addr k) q := by
  classical
  funext i
  by_cases e : ∃ f, l.physical f=i
  · obtain ⟨f,rfl⟩ := e
    rw [l.get]
    by_cases fn : f=.num k
    · subst f; simp [fieldValue,putPair,Put,physical]
    by_cases fd : f=.den k
    · subst f; simp [fieldValue,putPair,Put,physical]
    have hn : l.physical f≠l.addr k := fun eq => fn (l.injective (show l.physical f=l.physical (.num k) from eq))
    have hd : l.physical f≠l.addr k+1 := fun eq => fd (l.injective (show l.physical f=l.physical (.den k) from eq))
    simp only [putPair,Put,Function.update_of_ne hd,Function.update_of_ne hn,l.get]
    cases f <;> simp_all [fieldValue]
  · have hn : i≠l.addr k := by rintro rfl; exact e ⟨.num k,rfl⟩
    have hd : i≠l.addr k+1 := by rintro rfl; exact e ⟨.den k,rfl⟩
    simp [store,e,putPair,Put,hd,hn]

theorem Layout.setPort {K} (l : Layout K) (h : Headers) (a : Grid K) (p : Port) (z : ℤ) :
    l.store (Function.update h p (some z)) a=Put (l.store h a) p.reg.val z := by
  classical
  funext i
  by_cases e : ∃ f, l.physical f=i
  · obtain ⟨f,rfl⟩ := e
    rw [l.get]
    by_cases eq : f=.port p
    · subst f; simp [fieldValue,Put,physical]
    have hp : l.physical f≠p.reg.val := fun q => eq (l.injective (show l.physical f=l.physical (.port p) from q))
    simp only [Put,Function.update_of_ne hp,l.get]
    cases f <;> simp_all [fieldValue]
  · have hp : i≠p.reg.val := by rintro rfl; exact e ⟨.port p,rfl⟩
    simp [store,e,Put,hp]

abbrev Row {K} (l : Layout K) (h : Headers) (t : Text) (a b : Grid K) :=
  Path t (l.store h a) (l.store h b)

/-- Interpretation of a fixed address expression in an immutable register
environment, independent of the contents of every matrix. -/
structure AtCell {K} (l : Layout K) (h : Headers) (e : Entry) (k : K) : Prop where
  base : (h e.base).isSome
  stride : (h e.stride).isSome
  row : (h e.row).isSome
  col : (h e.col).isSome
  index : (h e.base).getD 0 +
    ((h e.row).getD 0 * (h e.stride).getD 0 + 2*(h e.col).getD 0) = (l.addr k : ℤ)

theorem AtCell.header {K l h e k} (v : @AtCell K l h e k) (a : Grid K) : e.header (l.store h a) := by
  simpa [Entry.header] using And.intro v.base ⟨v.stride,v.row,v.col⟩

theorem AtCell.pointer {K l h e k} (v : @AtCell K l h e k) (a : Grid K) : e.address (l.store h a)=(l.addr k : ℤ) := by
  simpa [Entry.address,word] using v.index

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
