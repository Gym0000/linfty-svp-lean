import LinftySVP.Layered.Impl.ReduceBasis.SizeDescending
import LinftySVP.Layered.Impl.ReduceBasis.ArrayBranch

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SizePass
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def rankRows : Counter := ⟨1,20,21,by decide,by decide,by decide⟩
def clearCoeff : Text := rankRows.code (literal 0 (coeffCell 20))
def writeChange : Text := .seq (rankRows.code (negateCell (coeffCell 20) (changeCell 20 16)))
  (literal 1 (changeCell 16 16))
def writeResult : Text := Gram.rows.code (copy (Gram.elem Gram.resCol 20) (outputCell 20 16))

variable {p m d r : ℕ} {hp : 257 < p} {bg : Store} {h : Headers}
local notation "L" => layout p m d hp bg

theorem clear_run (s : Static p m d r h) (g : Gram.Data m d) (t : Tables m d) (free : Gram.Free Gram.rows h) :
    Nonempty (Row L h clearCoeff (image g t) (image g {t with coeff := fun _ => some 0})) := by
  let state (i : ℕ) := {t with coeff := Gram.partialVec t.coeff (fun _ => 0) i}
  have loop := rankRows.run L h (fun i => image g (state i)) d (literal 0 (coeffCell 20)) s.rank free.1 free.2
  apply (by simpa [state,clearCoeff] using loop : _ → _)
  intro i
  have st := s.counter rankRows (by decide) (by decide) d i.val
  have idx : rankRows.env h d i.val 20=some (i.val : ℤ) := by simp [rankRows,Counter.env]
  let f := literalPath (l := L) (a := image g (state i.val)) (st.coeffAt idx) 0
  simpa [updateCoeff,state,Gram.partial_step] using Nonempty.intro f

theorem writeChange_run (s : Static p m d r h) (g : Gram.Data m d) (t : Tables m d)
    (j : Fin d) (jv : h 16=some (j.val : ℤ)) (free : Gram.Free Gram.rows h)
    (z : Fin d → ℤ) (coeff : ∀ i, t.coeff i=some (z i : ℚ)) :
    Nonempty (Row L h writeChange (image g t)
      (image g {t with change := Function.update t.change j (fun i => some (if i=j then 1 else -(z i : ℚ)))})) := by
  let f (i : Fin d) := -(z i : ℚ)
  let state (n : ℕ) := {t with change := Function.update t.change j (Gram.partialVec (t.change j) f n)}
  let mid := {t with change := Function.update t.change j (fun i => some (f i))}
  have loop := rankRows.run L h (fun k => image g (state k)) d (negateCell (coeffCell 20) (changeCell 20 16))
    s.rank free.1 free.2
  have iter (i : Fin d) :
      Nonempty (Row L (rankRows.env h d i.val) (negateCell (coeffCell 20) (changeCell 20 16))
        (image g (state i.val)) (image g (state (i.val+1)))) := by
    have c := s.counter rankRows (by decide) (by decide) d i.val
    have ix : rankRows.env h d i.val 20=some (i.val : ℤ) := by simp [rankRows,Counter.env]
    have jx : rankRows.env h d i.val 16=some (j.val : ℤ) := by simp [rankRows,Counter.env,jv]
    let path := negatePath (l := L) (a := image g (state i.val)) (c.coeffAt ix) (c.changeAt ix jx) (z i : ℚ) (coeff i)
    simpa [updateChange,state,Gram.partial_step,f,Function.update_idem] using Nonempty.intro path
  have whole : Nonempty (Row L h (rankRows.code (negateCell (coeffCell 20) (changeCell 20 16))) (image g t) (image g mid)) := by
    simpa [state,mid] using loop iter
  let diag := literalPath (l := L) (a := image g mid) (s.changeAt jv jv) 1
  have eq : Function.update (fun i => some (f i)) j (some 1)=fun i => some (if i=j then 1 else -(z i : ℚ)) := by
    funext i; by_cases e : i=j <;> simp [f,e]
  refine ⟨(Classical.choice whole).seq ?_⟩
  simpa [updateChange,mid,Function.update_idem,eq] using diag

theorem writeResult_run (s : Static p m d r h) (g : Gram.Data m d) (t : Tables m d)
    (j : Fin d) (jv : h 16=some (j.val : ℤ)) (free : Gram.Free Gram.rows h)
    (v : Point m) (rv : ∀ i, g.residual i=some (v i)) :
    Nonempty (Row L h writeResult (image g t)
      (image g {t with output := Function.update t.output j (fun i => some (v i))})) := by
  let state (k : ℕ) := {t with output := Function.update t.output j (Gram.partialVec (t.output j) v k)}
  have loop := Gram.rows.run L h (fun k => image g (state k)) m (copy (Gram.elem Gram.resCol 20) (outputCell 20 16))
    s.n free.1 free.2
  apply (by simpa [state,writeResult] using loop : _ → _)
  intro i
  have c := s.counter Gram.rows (by decide) (by decide) m i.val
  have ix := Gram.row_index h m i
  have jx := (Gram.row_keep h m i 16 (by decide)).trans jv
  let src := (c.toStatic.resAt (hp := hp) (bg := fun _ => none) ix).left (extra p m d hp bg) (separated hp bg)
  let path := copyPath (l := L) (a := image g (state i.val)) src (c.outputAt ix jx) (q := v i) (rv i)
  simpa [updateOutput,state,Gram.partial_step,Function.update_idem] using Nonempty.intro path

end LinftySVP.Layered.Main.Impl.ReduceBasis.SizePass
