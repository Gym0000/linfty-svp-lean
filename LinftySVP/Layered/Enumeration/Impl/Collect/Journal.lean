import LinftySVP.Layered.Enumeration.Impl.Collect.Common
import LinftySVP.Layered.Enumeration.Impl.Small.Journal

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf.Copy (Stored)
open Implementation (rationalInfNorm)
open scoped Classical
open private Small.layout_of_stored from LinftySVP.Layered.Enumeration.Impl.Small.Journal
open private Candidate.checked_exact from LinftySVP.Layered.Impl.Candidate

theorem push_accepted (a : Input) (j : Journal a.n) (x : Vec a.n)
    (hx : x ∈ lattice a.B ∧ x ≠ 0) :
    j.push a.B x =
      if rationalInfNorm x < j.rho then ⟨j.rows++[x],j.rows.length,rationalInfNorm x⟩
      else if rationalInfNorm x = j.rho then {j with rows := j.rows++[x]} else j := by
  simp only [Journal.push,checked_candidate a.B a.valid ⟨x,hx⟩]

theorem push_rejected (a : Input) (j : Journal a.n) (x : Vec a.n)
    (hx : ¬(x ∈ lattice a.B ∧ x ≠ 0)) : j.push a.B x = j := by
  have h : checked a.B x = none := by
    cases e : checked a.B x with
    | none => rfl
    | some c => exact (hx ((Candidate.checked_exact x).mp ⟨c,e⟩)).elim
  simp [Journal.push,h]

private def RowWords (p : Prices) (a : Input) (v : Vec a.n) : Prop :=
  v ∈ lattice a.B ∧ v ≠ 0 ∧ WordBound a (wordsV v) ∧
    ∀ i, bits (coord a.B v i) ≤ p.coordinate.atInput a

theorem seed_rep_of_words (s : Image) (R : ResourceBounds s.prices s.base) (a : Input)
    {m : Memory} (stored : Stored m (s.prices.logBase a) (Small.journalWords a (.seed a))) :
    journalRep s.prices a (.seed a) (Heap.slice (s.prices.logCells a) m) := by
  have room : (Journal.seed a).rows.length ≤ s.prices.slots a := by change 1 ≤ 2 + _; omega
  refine ⟨room,by simp [Journal.seed],fun v h => ?_,fun v h => by simp [Journal.active,Journal.seed] at h; subst v; rfl,
    Small.layout_of_stored room stored⟩
  simp only [Journal.seed,List.mem_singleton] at h; subst v
  have hp := (initial a.B a.valid).property
  have width : WordBound a (wordsV (initial a.B a.valid).val) := fun _ hz => seeded_bits a (List.mem_append_right _ hz)
  exact ⟨hp.1,hp.2,width,R.coord_bits a _ hp.1 width⟩

theorem kept_rep_of_words {p : Prices} {a : Input} {j : Journal a.n} {h : Heap} {m : Memory}
    (old : journalRep p a j h) (stored : Stored m (p.logBase a) (Small.journalWords a j)) :
    journalRep p a j (Heap.slice (p.logCells a) m) :=
  ⟨old.1,old.2.1,old.2.2.1,old.2.2.2.1,Small.layout_of_stored old.1 stored⟩

theorem push_rep_of_words {s : Image} {a : Input} {j : Journal a.n} {x : Vec a.n} {h : Heap} {m : Memory}
    (R : ResourceBounds s.prices s.base)
    (room : j.rows.length < s.prices.slots a) (old : journalRep s.prices a j h)
    (xWidth : WordBound a (wordsV x))
    (stored : Stored m (s.prices.logBase a) (Small.journalWords a (j.push a.B x))) :
    journalRep s.prices a (j.push a.B x) (Heap.slice (s.prices.logCells a) m) := by
  by_cases accepted : x ∈ lattice a.B ∧ x ≠ 0
  · have rows : ∀ v ∈ j.rows++[x], RowWords s.prices a v := fun v h => by
      rcases List.mem_append.mp h with h | h
      · exact old.2.2.1 v h
      · simp only [List.mem_singleton] at h; subst v
        exact ⟨accepted.1,accepted.2,xWidth,R.coord_bits a x accepted.1 xWidth⟩
    rw [push_accepted a j x accepted] at stored ⊢
    by_cases improves : rationalInfNorm x < j.rho
    · simp only [if_pos improves] at stored ⊢
      have le : (j.rows++[x]).length ≤ s.prices.slots a := by simp; omega
      exact ⟨le,by simp,rows,fun v hv => by simp [Journal.active,List.drop_left] at hv; subst v; rfl,
        Small.layout_of_stored le stored⟩
    · simp only [if_neg improves] at stored ⊢
      by_cases tie : rationalInfNorm x = j.rho
      · simp only [ite_eq_left tie] at stored ⊢
        have le : (j.rows++[x]).length ≤ s.prices.slots a := by simp; omega
        refine ⟨le,by have := old.2.1; simp; omega,rows,fun v hv => ?_,Small.layout_of_stored le stored⟩
        simp only [Journal.active,List.drop_append_of_le_length old.2.1.le,List.mem_toFinset,List.mem_append,List.mem_singleton] at hv
        exact hv.elim (fun h => old.2.2.2.1 v (List.mem_toFinset.mpr h)) (fun e => e.symm ▸ tie)
      · simp only [if_neg tie] at stored ⊢; exact kept_rep_of_words old stored
  · rw [push_rejected a j x accepted] at stored ⊢; exact kept_rep_of_words old stored

end LinftySVP.Layered.Enumeration.Impl.Collect
