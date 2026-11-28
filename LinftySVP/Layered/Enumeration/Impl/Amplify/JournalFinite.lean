import LinftySVP.Layered.Enumeration.Impl.Amplify.RoundCall
import Mathlib.Data.Set.Finite.List

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm LinftySVP.Layered.Main Main.Model Main.Impl.Basic
open scoped Classical

private def wordBox (k : ℕ) := Finset.Icc (-(2^k : ℤ)) (2^k)

private theorem box_mem {z : ℤ} {k : ℕ} (h : bits z ≤ k) : z ∈ wordBox k := by
  have hz : (z.natAbs : ℤ) < (2 : ℤ)^k := by exact_mod_cast (Nat.size_le.mp h)
  rw [Int.natCast_natAbs] at hz
  exact Finset.mem_Icc.mpr ⟨(abs_lt.mp hz).1.le,(abs_lt.mp hz).2.le⟩

private abbrev BoundedVector (a : Input) := {v : Vec a.n // WordBound a (wordsV v)}

private def vectorEncoding (a : Input) (v : BoundedVector a) :
    Fin a.n → (wordBox (payloadBits a)) × (wordBox (payloadBits a)) := fun i =>
  let q := v.val i
  have pair {z : ℤ} (h : z ∈ wordsQ q) : z ∈ wordsV v.val := by
    simp only [wordsV,List.mem_flatten,List.mem_ofFn]
    exact ⟨wordsQ q,⟨i,rfl⟩,h⟩
  (⟨q.num,box_mem (v.property _ (pair (by simp [wordsQ])))⟩,
    ⟨q.den,box_mem (v.property _ (pair (by simp [wordsQ])))⟩)

private theorem vector_finite (a : Input) : Finite (BoundedVector a) := by
  apply Finite.of_injective (vectorEncoding a)
  intro v u eq
  apply Subtype.ext
  funext i
  have n := congrArg (fun w => (w i).1.val) eq
  have d := congrArg (fun w => (w i).2.val) eq
  change (v.val i).num = (u.val i).num at n
  change ((v.val i).den : ℤ) = ((u.val i).den : ℤ) at d
  rw [← Rat.num_div_den (v.val i),← Rat.num_div_den (u.val i),n,Int.natCast_inj.mp d]

abbrev RealJournal (p : Prices) (a : Input) :=
  {j : Journal a.n // ∃ h : Heap, journalRep p a j h}

private def listOfBounded {p : Prices} {a : Input} (j : RealJournal p a) : List (BoundedVector a) :=
  j.val.rows.attach.map fun v => ⟨v.val,(j.property.choose_spec.2.2.1 v.val v.property).2.2.1⟩

private theorem erase_list {p : Prices} {a : Input} (j : RealJournal p a) :
    (listOfBounded j).map Subtype.val = j.val.rows := by
  simp [listOfBounded,List.map_map,Function.comp_def]

private theorem list_card {p : Prices} {a : Input} (j : RealJournal p a) :
    (listOfBounded j).length ≤ p.slots a := by
  simpa only [listOfBounded,List.length_map,List.length_attach] using j.property.choose_spec.1

private def journalEncoding (p : Prices) (a : Input) (j : RealJournal p a) :
    Fin (p.slots a+1) × {vs : List (BoundedVector a) // vs.length ≤ p.slots a} :=
  (⟨j.val.first,lt_of_lt_of_le j.property.choose_spec.2.1
    (Nat.le_succ_of_le j.property.choose_spec.1)⟩,⟨listOfBounded j,list_card j⟩)

private theorem journal_ext {n : ℕ} {j k : Journal n}
    (h₁ : j.rows = k.rows) (h₂ : j.first = k.first) (h₃ : j.rho = k.rho) : j = k := by
  cases j
  cases k
  cases h₁
  cases h₂
  cases h₃
  rfl

private theorem journal_inj {p : Prices} {a : Input} : Function.Injective (journalEncoding p a) := by
  intro j k eq
  have start := congrArg (fun v => v.1.val) eq
  have words := congrArg (fun v => v.2.val.map Subtype.val) eq
  change j.val.first = k.val.first at start
  change (listOfBounded j).map Subtype.val = (listOfBounded k).map Subtype.val at words
  rw [erase_list,erase_list] at words
  have haveJ := j.property.choose_spec.2.1
  have nz : (j.val.rows.drop j.val.first).length ≠ 0 := by
    rw [List.length_drop]
    omega
  have ne : j.val.rows.drop j.val.first ≠ [] := by
    intro eq
    exact nz (by rw [eq]; rfl)
  have nonempty : j.val.active.Nonempty := by
    obtain ⟨x,xs,he⟩ := List.exists_cons_of_ne_nil ne
    exact ⟨x,by simp [Journal.active,he]⟩
  obtain ⟨x,hx⟩ := nonempty
  have hEq : j.val.active = k.val.active := by unfold Journal.active; rw [words,start]
  have rad := (j.property.choose_spec.2.2.2.1 x hx).symm.trans
    (k.property.choose_spec.2.2.2.1 x (hEq ▸ hx))
  apply Subtype.ext
  exact journal_ext words start rad

/-- Any physical journal in a fixed image is one of finitely many possible
requests. This bounds the fuel chosen by a dependent call without charging
the construction of the finite set to any physical run. -/
theorem journal_finite (p : Prices) (a : Input) : Finite (RealJournal p a) := by
  haveI := vector_finite a
  haveI : Finite {vs : List (BoundedVector a) // vs.length ≤ p.slots a} :=
    List.finite_length_le (BoundedVector a) (p.slots a)
  exact Finite.of_injective (journalEncoding p a) journal_inj

end LinftySVP.Layered.Enumeration.Impl.Amplify
