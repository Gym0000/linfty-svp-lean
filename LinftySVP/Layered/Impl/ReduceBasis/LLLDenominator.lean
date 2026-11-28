import LinftySVP.Layered.Impl.ReduceBasis.LLLFold
import LinftySVP.Layered.Impl.ReduceBasis.GramTable

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5

def denCell := multiplyField (Gram.elem (Gram.basisCol 16) 20) true 31
def denRows := Gram.rows.code (Gram.cols.code denCell)
def denCode : Text := .seq (ArrayKernel.arithmetic [.lit 31 1]) denRows

theorem denInner {p m d h} (hp : 257 < p) (bg : Store) (s : Gram.Static p m d h)
    (a : Gram.Data m d) (i : Fin m) (row : h 20=some (i.val : ℤ))
    (free : Gram.Free Gram.cols h) (x : ℤ) (xv : h 31=some x) :
    let l := Gram.layout p m d hp bg
    Nonempty (Path (Gram.cols.code denCell) (l.store h a.grid)
      (l.store (Function.update h 31 (some (x*∏ j, ((a.basis i j).den : ℤ)))) a.grid)) := by
  intro l
  let entry (j : Fin d) := ((a.basis i j).den : ℤ)
  let val (k : ℕ) := x*prefProduct entry k
  have loop := accLoop Gram.cols l a.grid h 31 d val denCell s.rank (by decide) (by decide) (by decide) free
    (by simpa [val] using xv)
  apply (by simpa [entry,val] using loop : _ → _)
  intro j
  let hh := Function.update h (31 : Port) (some (val j.val))
  let cur := Gram.cols.env hh d j.val
  have sh := (updatedStatic s 31 (by decide) (val j.val)).counter Gram.cols (by decide) (by decide) d j.val
  have ri : cur 20=some (i.val : ℤ) := by simp [cur,hh,Gram.cols,Counter.env,row]
  have cj : cur 16=some (j.val : ℤ) := by simp [cur,Gram.cols,Counter.env]
  have acc : cur 31=some (val j.val) := by simp [cur,hh,Gram.cols,Counter.env]
  let step := multiplyPath (l := l) (a := a.grid) (sh.basisAt ri cj) true 31 _ (a.basis i j) acc rfl
  simpa only [denCell,val,prod_step,mul_assoc,entry,ite_true] using step

theorem denominatorPath {p m d h} (hp : 257 < p) (bg : Store) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (fr : Gram.Free Gram.rows h) (fc : Gram.Free Gram.cols h) :
    let l := Gram.layout p m d hp bg
    Nonempty (Path denCode (l.store h a.grid)
      (l.store (Function.update h 31 (some (denominator a.basis : ℤ))) a.grid)) := by
  intro l
  let one := Function.update h (31 : Port) (some (1 : ℤ))
  obtain ⟨init⟩ := arithPath l a.grid [.lit 31 1] h (by simp [defined,Arith.ready])
  let term (i : Fin m) := ∏ j, ((a.basis i j).den : ℤ)
  let val := prefProduct term
  have rowN : one 0=some (m : ℤ) := by simp [one,s.n]
  have f := accLoop Gram.rows l a.grid one 31 m val (Gram.cols.code denCell) rowN (by decide) (by decide)
    (by decide) (by simpa [one,Gram.Free,Gram.rows] using fr) (by simp [one,val])
  have each (i : Fin m) :
      let cur := Gram.rows.env (Function.update one (31 : Port) (some (val i.val))) m i.val
      Nonempty (Path (Gram.cols.code denCell) (l.store cur a.grid)
        (l.store (Function.update cur 31 (some (val (i.val+1)))) a.grid)) := by
    intro cur
    have stat := (updatedStatic (updatedStatic s 31 (by decide) 1) 31 (by decide) (val i.val)).counter
      Gram.rows (by decide) (by decide) m i.val
    have ri : cur 20=some (i.val : ℤ) := by simp [cur,Counter.env,Gram.rows]
    have ci : Gram.Free Gram.cols cur := by
      simpa [cur,Gram.cols,Gram.rows,Gram.Free,Counter.env,one] using fc
    have acc : cur 31=some (val i.val) := by simp [cur,Gram.rows,Counter.env]
    simpa only [val,prod_step,term] using denInner hp bg stat a i ri ci (val i.val) acc
  obtain ⟨done⟩ := f each
  have e : val m=(denominator a.basis : ℤ) := by simp [val,term,denominator]
  refine ⟨init.seq ?_⟩
  simpa [denRows,one,e,Function.update_idem,result,Arith.update,Arith.dst,Arith.val] using done

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
