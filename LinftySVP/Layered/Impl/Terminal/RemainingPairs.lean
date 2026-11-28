import LinftySVP.Layered.Impl.Terminal.SeekRows

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Model Kit Termination Search

variable {w : Window} {n L R : ℕ}
def candidates (d : GroupView w n L R) (l : Fin L) : List (Fin R) :=
  if d.light then d.rights else (buildPackedRecordQueryTree (Heavy.Builder.records d.rightMask d.rights)).query (upperClass (d.leftMask l))

def accepts (d : GroupView w n L R) (l : Fin L) (r : Fin R) : Bool :=
  if d.light then decide (Masks.hits n (d.rightMask r).val (d.leftMask l).val=0) else true

def rowPairs (d : GroupView w n L R) (l : Fin L) (k : ℕ) := (((d.candidates l).drop k).filter (d.accepts l)).map (Prod.mk l)
def pairsFrom (d : GroupView w n L R) (i k : ℕ) := match d.lefts.drop i with
  | [] => []
  | l::ls => d.rowPairs l k ++ ls.flatMap (fun j => d.rowPairs j 0)

theorem all_pairs (d : GroupView w n L R) (i : ℕ) : d.pairsFrom i 0=(d.lefts.drop i).flatMap (fun j => d.rowPairs j 0) := by
  unfold pairsFrom; cases d.lefts.drop i <;> rfl

theorem split_rows (d : GroupView w n L R) {i : ℕ} (hi : i < d.lefts.length) (k : ℕ) :
    d.pairsFrom i k=d.rowPairs d.lefts[i] k++d.pairsFrom (i+1) 0 := by
  rw [all_pairs,pairsFrom,List.drop_eq_getElem_cons hi]

theorem rank_source (d : GroupView w n L R) (l : Fin L) (k : ℕ) : d.rightAt l k=(d.candidates l)[k]? := by
  unfold rightAt candidates; cases d.light <;> rfl

theorem at_report (d : GroupView w n L R) {i k : ℕ} (hi : i < d.lefts.length) {r : Fin R}
    (rank : d.rightAt d.lefts[i] k=some r) (ok : d.accepts d.lefts[i] r=true) :
    d.pairsFrom i k=(d.lefts[i],r)::d.pairsFrom i (k+1) := by
  obtain ⟨idx,at_⟩ := List.getElem?_eq_some_iff.mp ((rank_source d _ _).symm.trans rank)
  rw [split_rows d hi k,split_rows d hi (k+1)]
  simp only [rowPairs,List.drop_eq_getElem_cons idx,List.filter_cons,at_,ok,if_true,List.map_cons,List.cons_append]

theorem at_reject (d : GroupView w n L R) {i k : ℕ} (hi : i < d.lefts.length) {r : Fin R}
    (rank : d.rightAt d.lefts[i] k=some r) (no : d.accepts d.lefts[i] r=false) : d.pairsFrom i k=d.pairsFrom i (k+1) := by
  obtain ⟨idx,at_⟩ := List.getElem?_eq_some_iff.mp ((rank_source d _ _).symm.trans rank)
  rw [split_rows d hi k,split_rows d hi (k+1)]
  simp only [rowPairs,List.drop_eq_getElem_cons idx,List.filter_cons,at_,no,Bool.false_eq_true,if_false]

theorem at_row_end (d : GroupView w n L R) {i k : ℕ} (hi : i < d.lefts.length) (exhausted : (d.candidates d.lefts[i]).length ≤ k) :
    d.pairsFrom i k=d.pairsFrom (i+1) 0 := by
  rw [split_rows d hi k]; simp [rowPairs,List.drop_eq_nil_iff.mpr exhausted]

theorem finished_rows (d : GroupView w n L R) (k : ℕ) : d.pairsFrom d.lefts.length k=[] := by simp [pairsFrom]

/-- Number of remaining unchecked light positions and left-row changes.
Heavy selection needs one lookup for a reported rank and one change at the end of a row. -/
def potential (d : GroupView w n L R) (i k : ℕ) :=
  if d.light then (d.lefts.length-i)*(d.rights.length+1)-k else d.lefts.length-i

theorem potential_start (d : GroupView w n L R) :
    d.potential 0 0=if d.light then d.lefts.length*d.rights.length+d.lefts.length else d.lefts.length := by
  simp [potential,Nat.mul_add]

theorem potential_rank (d : GroupView w n L R) (i k : ℕ) : d.potential i (k+1) ≤ d.potential i k := by unfold potential; split <;> omega

theorem potential_skip (d : GroupView w n L R) {i k : ℕ} (hi : i < d.lefts.length) (light : d.light=true) (idx : k < d.rights.length) :
    d.potential i (k+1)+1 ≤ d.potential i k := by
  have floor := Nat.le_mul_of_pos_left (d.rights.length+1) (show 0 < d.lefts.length-i by omega)
  simp only [potential,light,if_true]; omega

theorem potential_next (d : GroupView w n L R) {i k : ℕ} (hi : i < d.lefts.length) (valid : k ≤ d.maxRank) :
    d.potential (i+1) 0+1 ≤ d.potential i k := by
  have size : d.lefts.length-i=d.lefts.length-(i+1)+1 := by omega
  cases run : d.light
  · simp only [potential,run,Bool.false_eq_true,if_false]; omega
  · simp only [maxRank,run,if_true] at valid
    simp only [potential,run,if_true,Nat.sub_zero,size,Nat.add_mul,Nat.one_mul]; omega

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
