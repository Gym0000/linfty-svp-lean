import LinftySVP.Layered.Impl.Terminal.Directory
import LinftySVP.Search.TerminalOriginalDirectoryOrder
import LinftySVP.Search.TerminalRadixSortMath
import LinftySVP.Algorithm.StructuredSpec
import LinftySVP.Algorithm.StructuredMemory
import LinftySVP.Algorithm.StructuredEffects
import LinftySVP.Algorithm.Procedure
import LinftySVP.Implementation.RepresentationBounds
import LinftySVP.Implementation.MachineRepresentation
import LinftySVP.Search.Terminal
import LinftySVP.Algorithm.Structured
import LinftySVP.Preprocessing.RoundingArithmetic
import LinftySVP.Algorithm.Leaf
import LinftySVP.Superlattice.StartingWidth
import LinftySVP.Algorithm.Constructors.ExpressionsWidths
import LinftySVP.Search.InternalWork
import LinftySVP.Implementation.FractionNormalize
import LinftySVP.Implementation.Arithmetic
import LinftySVP.Preprocessing.MatrixEncoding
import LinftySVP.Preprocessing.NatEncoding
import LinftySVP.Algorithm.TimeCap
import LinftySVP.Algorithm.Specification
import FastersvpLean.GDD26.A4MathCompletion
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
import LinftySVP.Search.PrefixTableCost
import LinftySVP.Search.PrefixTable
import LinftySVP.Preprocessing.RationalGS
import LinftySVP.Search.TerminalRadix

/-! The two-word runtime record uses one combined occurrence ID. In each
stable run the left IDs form its first interval, and subtracting the left
list size recovers each original right ID in the remaining interval. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory
open Search.Terminal Moments

def combined {α : Type} (L R : OccurrenceList α) : TaggedID L R → ℕ
  | .inl i => i.val
  | .inr j => L.length+j.val

def compactRecord {α : Type} (L R : OccurrenceList α) (key : α → ℕ) (i : TaggedID L R) : Radix.Record :=
  ⟨key (taggedValue L R i),combined L R i,0⟩

theorem sides {α : Type} (L R : OccurrenceList α) (key : α → ℕ)
    (g : Search.Terminal.Group (TaggedID L R)) (mem : g ∈ labelGroups L R key) :
    g.members = (leftIds g).map Sum.inl ++ (rightIds g).map Sum.inr := by
  let f := fun i : TaggedID L R => decide (key (taggedValue L R i) = g.label)
  have sorted : g.members = (taggedIds L R).filter f := group_members L R key g mem
  obtain ⟨ls,rs,eqn⟩ : ∃ (ls : List L.ID) (rs : List R.ID),
      g.members = ls.map Sum.inl ++ rs.map Sum.inr := by
    use (List.finRange L.length).filter (fun i => f (.inl i)),
      (List.finRange R.length).filter (fun j => f (.inr j))
    rw [sorted,taggedIds,List.filter_append]
    simp only [List.filter_map,Function.comp_def]
  simp only [leftIds,rightIds,eqn,List.filterMap_append,List.filterMap_map,Function.comp_def,
    Sum.getLeft?_inl,Sum.getLeft?_inr,Sum.getRight?_inl,Sum.getRight?_inr,
    List.filterMap_some,List.filterMap_none,List.append_nil,List.nil_append]

theorem group_ids {α : Type} (L R : OccurrenceList α) (key : α → ℕ)
    (g : Search.Terminal.Group (TaggedID L R)) (mem : g ∈ labelGroups L R key) :
    g.members.map (combined L R) = (leftIds g).map Fin.val ++ (rightIds g).map (fun j => L.length+j.val) := by
  conv_lhs => rw [sides L R key g mem]
  simp only [List.map_append,List.map_map,Function.comp_def,combined]

end LinftySVP.Layered.Main.Impl.Terminal.Directory
