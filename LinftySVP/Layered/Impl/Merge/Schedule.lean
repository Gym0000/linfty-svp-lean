import LinftySVP.Layered.Impl.Merge.Window

/-! Logical cursor for the fixed left scan. Equal vectors at distinct positions
are still different visits. Each tail discards exactly the report just selected. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Schedule
open Algorithm Model Search Moments

variable (A : Instance)
abbrev Pair (A : Instance) := Vec A.n × Vec A.n
def pairs (x : Vec A.n) := (A.idsFor x).map fun i => (x,A.Y.value i)
def rows (xs : List (Vec A.n)) := xs.flatMap (pairs A)
def rest (xs : List (Vec A.n)) := Seek.remaining A.R A.Y xs
def skipped (xs : List (Vec A.n)) := xs.takeWhile fun x => (A.idsFor x).isEmpty

theorem partition (xs : List (Vec A.n)) : skipped A xs ++ rest A xs = xs := List.takeWhile_append_dropWhile

theorem rows_skip (xs : List (Vec A.n)) : rows A (rest A xs) = rows A xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases empty : A.idsFor x = []
    · have test : (Seek.reports A.R A.Y x).isEmpty = true := List.isEmpty_iff.mpr empty
      simpa [rest,Seek.remaining,test,rows,pairs,empty] using ih
    · have test : (Seek.reports A.R A.Y x).isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
      simp [rest,Seek.remaining,test]

theorem first_live (xs : List (Vec A.n)) {x tail} (found : rest A xs = x::tail) : A.idsFor x ≠ [] := by
  induction xs with
  | nil => cases found
  | cons y ys ih =>
    by_cases zero : A.idsFor y = []
    · have test : (Seek.reports A.R A.Y y).isEmpty = true := List.isEmpty_iff.mpr zero
      apply ih; simpa [rest,Seek.remaining,test] using found
    · have test : (Seek.reports A.R A.Y y).isEmpty = false := List.isEmpty_eq_false_iff.mpr zero
      have eq : y = x ∧ ys = tail := by simpa [rest,Seek.remaining,test] using found
      exact eq.1 ▸ zero

structure Cursor where
  before : List (Vec A.n)
  x : Vec A.n
  tail : List (Vec A.n)
  split : A.xs = before ++ x :: tail
  rank : ℕ
  valid : rank < (A.idsFor x).length

namespace Cursor
variable {A} (c : Cursor A)
def occurrence : A.Y.ID := (A.idsFor c.x)[c.rank]'c.valid
def y := A.Y.value c.occurrence
def leftAddress := A.left+2*A.n*c.before.length
def suffix : List (Pair A) := (pairs A c.x).drop c.rank ++ rows A c.tail
def pending := (pairs A c.x).drop (c.rank+1) ++ rows A c.tail

theorem id_get : (A.idsFor c.x)[c.rank]? = some c.occurrence := List.getElem?_eq_getElem c.valid
theorem expose : c.suffix = (c.x,c.y) :: c.pending := by
  rw [suffix,List.drop_eq_getElem_cons (by simpa [pairs] using c.valid),List.cons_append,pending]
  simp only [pairs,List.getElem_map,y,occurrence]

theorem member : c.x ∈ A.xs := by rw [c.split]; simp

def advance (next : c.rank+1 < (A.idsFor c.x).length) : Cursor A :=
  {c with rank := c.rank+1,valid := next}

theorem advance_pending (next : c.rank+1 < (A.idsFor c.x).length) : (c.advance next).suffix = c.pending := rfl

theorem last_pending (last : c.rank+1 = (A.idsFor c.x).length) : c.pending = rows A c.tail := by
  simp [pending,last,pairs]

end Cursor

def first (p xs : List (Vec A.n)) {head tail} (parts : A.xs = p++xs) (rc : rest A xs = head::tail) : Cursor A where
  before := p++skipped A xs
  x := head
  tail := tail
  split := by rw [List.append_assoc,←rc,partition,←parts]
  rank := 0
  valid := List.length_pos_iff.mpr (first_live A xs rc)

theorem first_suffix (p xs : List (Vec A.n)) {head tail} (parts : A.xs = p++xs) (rc : rest A xs = head::tail) :
    (first A p xs parts rc).suffix = rows A xs := by
  rw [← rows_skip A xs,rc]
  rfl

theorem first_ptr (p xs : List (Vec A.n)) {head tail} (parts : A.xs = p++xs) (rc : rest A xs = head::tail) :
    (first A p xs parts rc).leftAddress = A.left+2*A.n*p.length+2*A.n*(xs.length-(rest A xs).length) := by
  have h := congrArg List.length (partition A xs)
  rw [List.length_append] at h
  have eq : xs.length-(rest A xs).length = (skipped A xs).length := by omega
  simp only [Cursor.leftAddress,first,List.length_append,eq,Nat.mul_add,Nat.add_assoc]

theorem no_pairs {xs : List (Vec A.n)} (done : rest A xs = []) : rows A xs = [] := by rw [← rows_skip A xs,done]; rfl

theorem model (h : 0 ≤ A.d.ell) :
    Model.merge A.a.S A.d A.level A.xs A.ys =
      Model.reserved (Wcap A.n A.a.S) (setupFee A.n A.a.S A.xs.length A.ys.length)
        (fun left => Model.mergeScan A.a.S A.R.value A.r.value (rows A A.xs) left []) := by
  let Y := A.Y
  let R := A.R.value
  let f (x : Vec A.n) := (InternalWork.queryIds Y (ternary R) x).map fun k => (x,Y.value k)
  have eqn :
      ((InternalWork.candidatePairIds (OccurrenceList.ofList A.xs) Y (ternary R)).map
        fun ij => ((OccurrenceList.ofList A.xs).value ij.1,Y.value ij.2)) = rows A A.xs := by
    simp only [InternalWork.candidatePairIds,List.map_flatMap,List.map_map,Function.comp_def]
    change (List.finRange A.xs.length).flatMap (fun i => f (A.xs.get i)) = A.xs.flatMap f
    rw [show (List.finRange A.xs.length).flatMap (fun i => f (A.xs.get i)) =
        ((List.finRange A.xs.length).map A.xs.get).flatMap f by rw [List.flatMap_map]]
    rw [← List.ofFn_eq_map,List.ofFn_get]
  unfold Model.merge
  rw [← (WireFacts.radius_value A.a A.d.ell h _),← (WireFacts.radius_value A.a A.d.ell h _)]
  exact congrArg (Model.reserved (Wcap A.n A.a.S) _) (funext fun left =>
    congrArg (fun ps => mergeScan A.a.S R A.r.value ps left []) eqn)

end LinftySVP.Layered.Main.Impl.Merge.Schedule
