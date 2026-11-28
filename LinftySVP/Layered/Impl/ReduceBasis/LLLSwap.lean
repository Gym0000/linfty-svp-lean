import LinftySVP.Layered.Impl.ReduceBasis.LLLModel

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def swapRow : Text := .seq (copy (Gram.elem (Gram.basisCol 18) 20) Gram.ratioCell)
  (.seq (copy (Gram.elem (Gram.basisCol 16) 20) (Gram.elem (Gram.basisCol 18) 20))
    (copy Gram.ratioCell (Gram.elem (Gram.basisCol 16) 20)))
def swapCode : Text := Gram.rows.code swapRow

private theorem updateBasis {m d} (a : Gram.Data m d) (r : Fin m) (j : Fin d) (q : ℚ) :
    Function.update a.grid (.basis r j) (some q) =
      {a with basis := Function.update a.basis r (Function.update (a.basis r) j q)}.grid := by
  funext k; cases k with
  | basis t c =>
    by_cases er : t=r <;> by_cases ec : c=j <;> simp_all [Gram.Data.grid,Function.update]
  | _ => simp [Gram.Data.grid,Function.update_apply]

private def progress {m d} (A : Mat m d) (i j : Fin d) (n : ℕ) : Mat m d :=
  fun r k => if r.val < n then swap A i j r k else A r k

theorem swapPath {p m d h} (hp : 257 < p) (bg : Store) (s : Gram.Static p m d h)
    (a : Gram.Data m d) (i j : Fin d) (iv : h 18=some (i.val : ℤ)) (jv : h 16=some (j.val : ℤ))
    (free : Gram.Free Gram.rows h) (unused : a.ratio=none) :
    Gram.DataRow (Gram.layout p m d hp bg) h swapCode a {a with basis := swap a.basis i j} := by
  let l := Gram.layout p m d hp bg
  let S (k : ℕ) := {a with basis := progress a.basis i j k}
  have z : progress a.basis i j 0=a.basis := by funext r c; simp [progress]
  have full : progress a.basis i j m=swap a.basis i j := by funext r c; simp [progress,r.isLt]
  have loop := Gram.rows.run l h (fun k => (S k).grid) m swapRow s.n free.1 free.2
  apply (by simpa [S,z,full,swapCode,Gram.DataRow] using loop : _ → _)
  intro r
  have sh := s.counter Gram.rows (by decide) (by decide) m r.val
  have hx := Gram.row_index h m r
  have x := sh.basisAt (hp := hp) (bg := bg) hx ((Gram.row_keep h m r 18 (by decide)).trans iv)
  have y := sh.basisAt (hp := hp) (bg := bg) hx ((Gram.row_keep h m r 16 (by decide)).trans jv)
  let now := S r.val
  let mid := {now with ratio := some (a.basis r i)}
  let B₁ := Function.update now.basis r (Function.update (now.basis r) i (a.basis r j))
  let next := {mid with basis := B₁}
  have val (k : Fin d) : now.basis r k=a.basis r k := by simp [now,S,progress]
  let f := copyPath (a := now.grid) x sh.ratioAt (show now.grid (.basis r i)=some (a.basis r i) from congrArg some (val i))
  let g := copyPath (a := mid.grid) y x (show mid.grid (.basis r j)=some (a.basis r j) from congrArg some (val j))
  let u := copyPath (a := next.grid) sh.ratioAt y (show next.ratio=some (a.basis r i) from rfl)
  have f' : Row l (Gram.rows.env h m r.val) (copy (Gram.elem (Gram.basisCol 18) 20) Gram.ratioCell) now.grid mid.grid := by
    simpa only [Gram.updateRatio] using f
  have g' : Row l (Gram.rows.env h m r.val) (copy (Gram.elem (Gram.basisCol 16) 20) (Gram.elem (Gram.basisCol 18) 20)) mid.grid next.grid := by
    simpa only [updateBasis] using g
  refine ⟨(f'.seq (g'.seq u)).weaken ?_⟩
  rw [updateBasis]
  apply Gram.grid_le
  intro k q hk
  cases k with
  | basis t c =>
    by_cases e : t=r
    · subst t
      by_cases ci : c=i <;> by_cases cj : c=j <;>
        simp_all [Gram.Data.grid,Function.update,next,mid,B₁,now,S,progress,swap,Equiv.swap_apply_def]
    · have ne : t.val≠r.val := fun eq => e (Fin.ext eq)
      have iff : t.val < r.val+1 ↔ t.val < r.val := by omega
      simpa [Gram.Data.grid,Function.update,next,mid,B₁,now,S,progress,e,iff,le_iff_lt_or_eq,ne] using hk
  | _ => simp_all [Gram.Data.grid,S,next,mid,now]

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
