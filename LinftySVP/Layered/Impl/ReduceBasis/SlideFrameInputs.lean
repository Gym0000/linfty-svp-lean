import LinftySVP.Layered.Impl.ReduceBasis.SlideTidyFrameSeed

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePort
open Algorithm Structured Kit ArrayKernel C5 MV
open ArrayAudit (Words facts)
open SlideWire (word changeGrid)
open SlideInstall (Data Local)
open private SlideTidyFrame.packed from LinftySVP.Layered.Impl.ReduceBasis.SlideTidyFrameSeed
open private Gram.index_lt from LinftySVP.Layered.Impl.ReduceBasis.GramLayout

def header {m d} (fp : ℕ) (a : Args m d) (e : Entry) : List ℤ :=
  [m,d,basisBase fp,changeBase fp m d,coeffBase fp m d,a.k,a.start,a.len,if a.dual then 1 else 0,
    a.fuel,outputBase fp m d,scratchBase fp a e]
def cursors {m d} (fp : ℕ) (a : Args m d) (e : Entry) : List ℤ :=
  [descBase fp m d,dataBase fp a e,0]
def fields {m d} (fp : ℕ) (a : Args m d) (e : Entry) : Store :=
  fun i => if i<12 then (header fp a e)[i]? else if 14 ≤ i then (cursors fp a e)[i-14]? else none

theorem fields_local {m d} (fp : ℕ) (a : Args m d) (e : Entry) : Local (fields fp a e) := by
  intro i z hz
  by_contra h
  have lo : 96 ≤ i := by simpa [SlideCalls.frameWords] using Nat.le_of_not_gt h
  rw [fields,ite_eq_right (by omega),ite_eq_left (by omega),List.getElem?_eq_none_iff.mpr (by simp [cursors]; omega)] at hz
  contradiction

private def common {m d} (fp : ℕ) (a : Args m d) (e : Entry) : Words :=
  putAt (putAt (putAt (putAt ∅ 3 [fp]) fp (header fp a e)) (fp+14) (cursors fp a e)) (basisBase fp) (basisData a.basis)

private theorem before_change {m d fp i} (a : Args m d) (e : Entry) (hi : i<changeBase fp m d) :
    (seed fp a e)[i]?=(common fp a e)[i]? := by
  cases e with
  | install => exact Plane.put_before _ _ _ (hi.trans_le (Nat.le_add_right ..))
  | shortVia => rfl
  | _ => exact Plane.put_before _ _ _ hi

/-- All seven public seeds expose the live parent fields and every word of B. -/
theorem readEntry {m d fp} (a : Args m d) (e : Entry) (hp : 257<fp) {u : Memory}
    (src : Represents (facts (seed fp a e)) u) :
    SlideFrame.At fp (fields fp a e) u ∧ Data (word a.basis) (basisBase fp) u := by
  let bank₀ := putAt (∅ : Words) 3 [fp]
  let hd := putAt bank₀ fp (header fp a e)
  let log₀ := putAt hd (fp+14) (cursors fp a e)
  have low {i z} (hi : i<basisBase fp) (hit : log₀[i]?=some z) : u i=z := by
    apply src
    rw [show facts (seed fp a e) i=(seed fp a e)[i]? from rfl,before_change _ _ (hi.trans_le (Nat.le_add_right ..))]
    exact (Plane.put_before _ _ _ hi).trans hit
  have first {i z} (hi : i<fp+12) (hit : hd[i]?=some z) : u i=z := by
    apply low (by dsimp [basisBase,SlideCalls.frameWords]; omega)
    exact (Plane.put_before _ _ _ (by omega)).trans hit
  refine ⟨⟨first (by omega) (by
    rw [show hd[3]?=bank₀[3]? from Plane.put_before _ _ _ (by omega)]
    exact Plane.put_inside _ 3 [fp] (k := 0) (by simp)),hp,?_⟩,SlideWire.fromPairs _ _ _ ?_⟩
  · intro i z h
    by_cases lt : i<12
    · obtain ⟨ok,eq⟩ := List.getElem?_eq_some_iff.mp (by simpa [fields,lt] using h : (header fp a e)[i]?=some z)
      exact first (by omega) ((Plane.put_inside bank₀ fp _ ok).trans (congrArg some eq))
    by_cases ge : 14 ≤ i
    · obtain ⟨ok,eq⟩ := List.getElem?_eq_some_iff.mp (by simpa [fields,lt,ge] using h : (cursors fp a e)[i-14]?=some z)
      have len : i-14<3 := by simpa [cursors] using ok
      apply low (by dsimp [basisBase,SlideCalls.frameWords]; omega)
      rw [show fp+i=fp+14+(i-14) by omega]
      exact (Plane.put_inside hd _ _ ok).trans (congrArg some eq)
    · simp [fields,lt,ge] at h
  · intro i j
    have rd (b : Fin 2) (z : ℤ) (val : (qs (a.basis i j))[b.val]?=some z) :
        u (basisBase fp+2*(i.val*d+j.val)+b.val)=z := by
      have ij := Gram.index_lt i j; have bit := b.isLt
      apply src
      rw [show facts (seed fp a e) _=(seed fp a e)[_]? from rfl,before_change a e (by dsimp [changeBase]; omega)]
      exact (SlideTidyFrame.packed a.basis _ log₀ i j b).trans val
    exact ⟨rd 0 _ rfl,rd 1 _ rfl⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePort
