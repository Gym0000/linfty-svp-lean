import LinftySVP.Layered.Impl.ReduceBasis.SlideArrayCost

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideArrayCost LLL
open Preprocessing FasterSVP.GDD26
open private LLL.progress LLL.updateBasis from LinftySVP.Layered.Impl.ReduceBasis.LLLSwap
open private LLL.setU from LinftySVP.Layered.Impl.ReduceBasis.LLLIteration

theorem basisRows {p m d h} (hp : 257 < p) (bg : Store) (s : Gram.Static p m d h)
    (a : Gram.Data m d) (i j : Fin d) (iv : h 18=some (i.val : ℤ)) (jv : h 16=some (j.val : ℤ))
    (free : Gram.Free Gram.rows h) (unused : a.ratio=none) :
    let l := Gram.layout p m d hp bg
    Within swapCode (l.store h a.grid) (l.store h {a with basis := swap a.basis i j}.grid) (5+(48+6)*m) := by
  let l := Gram.layout p m d hp bg
  let S (k : ℕ) := {a with basis := LLL.progress a.basis i j k}
  have z : LLL.progress a.basis i j 0=a.basis := by funext r c; simp [LLL.progress]
  have full : LLL.progress a.basis i j m=swap a.basis i j := by funext r c; simp [LLL.progress,r.isLt]
  have loop := counter Gram.rows l h (fun k => (S k).grid) m 48 swapRow s.n free.1 free.2
  apply (by simpa [S,z,full,swapCode,Gram.DataRow] using loop : _ → _)
  intro r
  apply Within.ofStraight (price := rfl)
  have sh := s.counter Gram.rows (by decide) (by decide) m r.val
  have hx := Gram.row_index h m r
  have x := sh.basisAt (hp := hp) (bg := bg) hx ((Gram.row_keep h m r 18 (by decide)).trans iv)
  have y := sh.basisAt (hp := hp) (bg := bg) hx ((Gram.row_keep h m r 16 (by decide)).trans jv)
  let now := S r.val
  let mid := {now with ratio := some (a.basis r i)}
  let B₁ := Function.update now.basis r (Function.update (now.basis r) i (a.basis r j))
  let next := {mid with basis := B₁}
  have val (k : Fin d) : now.basis r k=a.basis r k := by simp [now,S,LLL.progress]
  let f := copyPath (a := now.grid) x sh.ratioAt (show now.grid (.basis r i)=some (a.basis r i) from congrArg some (val i))
  let g := copyPath (a := mid.grid) y x (show mid.grid (.basis r j)=some (a.basis r j) from congrArg some (val j))
  let u := copyPath (a := next.grid) sh.ratioAt y (show next.ratio=some (a.basis r i) from rfl)
  have f' : Row l (Gram.rows.env h m r.val) (copy (Gram.elem (Gram.basisCol 18) 20) Gram.ratioCell) now.grid mid.grid := by
    simpa only [Gram.updateRatio] using f
  have g' : Row l (Gram.rows.env h m r.val) (copy (Gram.elem (Gram.basisCol 16) 20) (Gram.elem (Gram.basisCol 18) 20)) mid.grid next.grid := by
    simpa only [LLL.updateBasis] using g
  refine ⟨(f'.seq (g'.seq u)).weaken ?_⟩
  rw [LLL.updateBasis]
  apply Gram.grid_le
  intro k q hk
  cases k with
  | basis t c =>
    by_cases e : t=r
    · subst t
      by_cases ci : c=i <;> by_cases cj : c=j <;>
        simp_all [Gram.Data.grid,Function.update,next,mid,B₁,now,S,LLL.progress,swap,Equiv.swap_apply_def]
    · have ne : t.val≠r.val := fun eq => e (Fin.ext eq)
      have iff : t.val < r.val+1 ↔ t.val < r.val := by omega
      simpa [Gram.Data.grid,Function.update,next,mid,B₁,now,S,LLL.progress,e,iff,le_iff_lt_or_eq,ne] using hk
  | _ => simp_all [Gram.Data.grid,S,next,mid,now]

theorem changeRows {p m d h} (hp : 257 < p) (bg : Store) (s : Static p m d h) (a : StateData m d)
    (V : Change d) (i j : Fin d) (iv : h 18=some (i.val : ℤ)) (jv : h 16=some (j.val : ℤ))
    (src : ∀ r c, a.v r c=some (V r c : ℚ)) (old : ∀ r c, a.u r c=some (V r c : ℚ))
    (fr : Gram.Free SizePass.rankRows h) :
    let l := layout p m d hp bg
    Within swapU (l.store h a.grid) (l.store h {a with u := fun r c => some ((swap (α := ℤ) V i j r c : ℤ) : ℚ)}.grid) (5+(32+6)*d) := by
  intro l
  let row (k : ℕ) (r c : Fin d) := if r.val<k then some ((swap (α := ℤ) V i j r c : ℤ) : ℚ) else a.u r c
  let S (k : ℕ) := {a with u := row k}
  have zero : S 0=a := by simp [S,row]
  have last : S d={a with u := fun r c => some ((swap (α := ℤ) V i j r c : ℤ) : ℚ)} := by
    have e : row d=fun r c => some ((swap (α := ℤ) V i j r c : ℤ) : ℚ) := by funext r c; simp [row,r.isLt]
    simp [S,e]
  rw [← zero,← last]
  apply counter SizePass.rankRows l h (fun k => (S k).grid) d 32 swapUCell s.rank fr.1 fr.2
  intro r
  apply Within.ofStraight (price := rfl)
  let cur := SizePass.rankRows.env h d r.val
  have sh := s.counter SizePass.rankRows (by decide) (by decide) (by decide) (by decide) d r.val
  have ix : cur 18=some (i.val : ℤ) := by simp [cur,SizePass.rankRows,Counter.env,iv]
  have jx : cur 16=some (j.val : ℤ) := by simp [cur,SizePass.rankRows,Counter.env,jv]
  have rx : cur 20=some (r.val : ℤ) := by simp [cur,SizePass.rankRows,Counter.env]
  let mid := {S r.val with u := Function.update (row r.val) r (Function.update (row r.val r) i (some (V r j : ℚ)))}
  let f := copyPath (l := l) (a := (S r.val).grid) (sh.vAt rx jx) (sh.uAt rx ix) (src r j)
  let g := copyPath (l := l) (a := mid.grid) (sh.vAt rx ix) (sh.uAt rx jx) (src r i)
  have f' : Row l cur (copy (Gram.elem (vCol 20) 16) (Gram.elem (uCol 20) 18)) (S r.val).grid mid.grid := by
    simpa only [LLL.setU] using f
  refine ⟨(f'.seq g).weaken ?_⟩
  rw [LLL.setU]; apply Gram.grid_le
  intro key z hz; rcases key with key|key
  · exact hz
  · cases key with
    | current t c =>
      by_cases eq : t=r
      · subst t; by_cases ci : c=i <;> by_cases cj : c=j <;>
          simp_all [mid,S,row,StateData.grid,StateData.aux,Function.update_apply,swap,Equiv.swap_apply_def]
      · have ne : t.val≠r.val := fun e => eq (Fin.ext e)
        have iff : t.val<r.val+1 ↔ t.val<r.val := by omega
        simpa [mid,S,row,StateData.grid,StateData.aux,Function.update_apply,eq,iff,le_iff_lt_or_eq,ne] using hz
    | _ => exact hz

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
