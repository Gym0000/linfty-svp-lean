import LinftySVP.Algorithm.Procedure
import LinftySVP.Algorithm.StructuredSpec
import LinftySVP.Algorithm.StructuredMemory
import LinftySVP.Implementation.RepresentationBounds
import LinftySVP.Algorithm.StructuredEffects
import LinftySVP.Search.InternalWork
import LinftySVP.Implementation.FractionNormalize
import LinftySVP.Implementation.MachineRepresentation
import LinftySVP.Algorithm.Structured
import LinftySVP.Preprocessing.RoundingArithmetic
import LinftySVP.Algorithm.Leaf
import LinftySVP.Implementation.Arithmetic
import LinftySVP.Preprocessing.MatrixEncoding
import LinftySVP.Preprocessing.NatEncoding
import LinftySVP.Algorithm.TimeCap
import LinftySVP.Algorithm.Specification
import FastersvpLean.GDD26.A4MathCompletion
import LinftySVP.Algorithm.Specification
import LinftySVP.Algorithm.SpaceFromTime
import LinftySVP.Preprocessing.Encoding
import LinftySVP.Literature.Primes
import LinftySVP.Random.Calls
import LinftySVP.Algorithm.Scales
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import LinftySVP.Literature.GeometryOfNumbers
import LinftySVP.Algorithm.StructuredRandom
import LinftySVP.Random.Bernoulli
import LinftySVP.Algorithm.Trial
import LinftySVP.Algorithm.Constructors.ExpressionsWidths
import Mathlib.FieldTheory.Finite.Basic
import LinftySVP.Superlattice.Labels
import LinftySVP.Search.TerminalRadix
import LinftySVP.Search.Terminal
import LinftySVP.Search.PrefixTableCost
import LinftySVP.Search.PrefixTable
import LinftySVP.Preprocessing.RationalGS
import Mathlib.Data.Rat.Floor
import LinftySVP.Search.TerminalRadixSortMath
import Mathlib.Data.List.Sort

/-! Exact order bridge from the executed stable radix passes to the
mathematical label groups. Equal keys retain original occurrence order;
no uniqueness of vector values or record identifiers is assumed. -/
noncomputable section
open scoped Classical
set_option Elab.async false
set_option linter.style.setOption false
set_option linter.style.whitespace false
set_option linter.style.longLine false

namespace LinftySVP.Search.Terminal.OriginalDirectoryOrder

variable {α : Type*}

theorem mem_of_filters (key : α→ℤ) (xs ys : List α)
    (h : ∀k,xs.filter (fun x=>decide (key x=k))=ys.filter (fun x=>decide (key x=k)))
    (x : α) : x∈xs ↔ x∈ys := by
  have he := h (key x)
  constructor
  · intro hx
    have hmem : x∈xs.filter (fun y=>decide (key y=key x)) := List.mem_filter.mpr ⟨hx,by simp⟩
    rw [he] at hmem
    exact (List.mem_filter.mp hmem).1
  · intro hx
    have hmem : x∈ys.filter (fun y=>decide (key y=key x)) := List.mem_filter.mpr ⟨hx,by simp⟩
    rw [←he] at hmem
    exact (List.mem_filter.mp hmem).1

theorem sorted_eq_of_filters (key : α→ℤ) (xs ys : List α)
    (hx : xs.Pairwise (fun a b=>key a ≤ key b))
    (hy : ys.Pairwise (fun a b=>key a ≤ key b))
    (hf : ∀k,xs.filter (fun x=>decide (key x=k))=ys.filter (fun x=>decide (key x=k))) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil=>rfl
    | cons b ys=>
      have h := (mem_of_filters key [] (b::ys) hf b).mpr (by simp)
      simp at h
  | cons a xs ih =>
    cases ys with
    | nil=>
      have h := (mem_of_filters key (a::xs) [] hf a).mp (by simp)
      simp at h
    | cons b ys=>
      have least (x : α) (zs : List α) (hs : (x::zs).Pairwise (fun a b=>key a ≤ key b))
          (z : α) (hz : z∈x::zs) : key x ≤ key z := by
        rcases List.mem_cons.mp hz with rfl|hz
        · exact le_rfl
        · exact (List.pairwise_cons.mp hs).1 z hz
      have hab := least a xs hx b ((mem_of_filters key _ _ hf b).mpr (by simp))
      have hba := least b ys hy a ((mem_of_filters key _ _ hf a).mp (by simp))
      have he := le_antisymm hab hba
      have h := hf (key a)
      simp only [List.filter_cons,he,decide_true,ite_true] at h
      have ha : a=b := (List.cons.inj h).1
      subst b
      apply congrArg (List.cons a)
      apply ih ys (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2
      intro k
      have h := hf k
      by_cases hk : key a=k <;> simpa [List.filter_cons,hk] using h

theorem mergeSort_filter (key : α→ℤ) (xs : List α) (k : ℤ) :
    (xs.mergeSort (fun a b=>decide (key a ≤ key b))).filter (fun x=>decide (key x=k))=
      xs.filter (fun x=>decide (key x=k)) := by
  let cmp := fun a b : α=>decide (key a ≤ key b)
  let pred := fun x : α=>decide (key x=k)
  have htrans : ∀a b c,cmp a b→cmp b c→cmp a c := by
    intro a b c hab hbc
    simp only [cmp,decide_eq_true_eq] at *
    exact hab.trans hbc
  have htotal : ∀a b,cmp a b || cmp b a := by
    intro a b
    simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
    exact le_total _ _
  have hp : (xs.filter pred).Pairwise (fun a b=>cmp a b) := by
    apply List.pairwise_of_forall_mem_list
    intro a ha b hb
    have ha' : key a=k := by simpa [pred] using (List.mem_filter.mp ha).2
    have hb' : key b=k := by simpa [pred] using (List.mem_filter.mp hb).2
    simp [cmp,ha',hb']
  have hs := List.sublist_mergeSort htrans htotal hp (List.filter_sublist (p:=pred) (l:=xs))
  have hs' : (xs.filter pred).Sublist ((xs.mergeSort cmp).filter pred) := by
    simpa [List.filter_filter] using hs.filter pred
  have he := (List.mergeSort_perm xs cmp).filter pred
  exact (hs'.eq_of_length he.length_eq.symm).symm

theorem rounds_eq_mergeSort (K : ℕ) (xs : List Radix.Record)
    (hb : ∀x∈xs,0 ≤ x.key∧x.key < (2:ℤ)^K) :
    Radix.rounds K xs=xs.mergeSort (fun a b=>decide (a.key ≤ b.key)) := by
  apply sorted_eq_of_filters Radix.Record.key
  · exact Radix.rounds_sorted K xs hb
  · simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le:=fun a b : Radix.Record=>decide (a.key ≤ b.key))
        (by intro a b c hab hbc;exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (by intro a b;simp only [Bool.or_eq_true,decide_eq_true_eq];exact le_total _ _) xs)
  · intro k
    exact (Radix.rounds_stable K k xs).trans (mergeSort_filter Radix.Record.key xs k).symm

theorem mapped_rounds (K : ℕ) (xs : List α) (label : α→ℕ) (record : α→Radix.Record)
    (key : ∀a,(record a).key=(label a:ℤ)) (hb : ∀a∈xs,label a < 2^K) :
    Radix.rounds K (xs.map record)=
      (xs.mergeSort (fun a b=>decide (label a ≤ label b))).map record := by
  rw [rounds_eq_mergeSort K (xs.map record) (by
    intro x hx
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
    rw [key]
    refine ⟨Int.natCast_nonneg _,?_⟩
    exact_mod_cast hb a ha)]
  symm
  apply List.map_mergeSort
  intro a ha b hb
  rw [key,key]
  norm_cast

end LinftySVP.Search.Terminal.OriginalDirectoryOrder
