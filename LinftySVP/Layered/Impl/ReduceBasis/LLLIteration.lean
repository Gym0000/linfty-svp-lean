import LinftySVP.Layered.Impl.ReduceBasis.LLLSubcalls
import LinftySVP.Layered.Impl.ReduceBasis.LLLSwap

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def updated {m d} (A : Mat m d) (U : Change d) := combine U (sizeReductionChange A 0)
def reducedData {m d} (A : Mat m d) (U : Change d) : StateData m d :=
  let g := Gram.stage (reduceSuffix A 0) d
  let f (i j : Fin d) := some (updated A U i j : ℚ)
  ⟨g,SizePass.stage A 0 d,f,f⟩

def iteration : Text := .seq SizePass.code (.seq multiply (.seq copyBasis (.seq copyU LLLCache.code)))

private theorem afterCopy {m d} (A : Mat m d) :
    let C := reduceSuffix A 0
    {Gram.stage A d with basis := C}=Gram.stage C d := by
  intro C
  have gs : rationalGS C=rationalGS A := preservedGS A 0
  have sq (j : Fin d) : gsSq C j=gsSq A j := by simp only [gsSq,gs]
  simp only [Gram.stage,gs,sq]

theorem iterationPath {p m d h} (hp : 257 < p) (bg : Store) (s : Static p m d h)
    (cache : LLLCache.Static p m d (cacheBase p m d) h)
    (A : Mat m d) (U : Change d) (fc : Gram.Free Gram.cols h) (fp : Gram.Free Gram.prior h) (fr : Gram.Free Gram.rows h) :
    let l := layout p m d hp bg
    let C := reduceSuffix A 0
    Nonempty (Path iteration (l.store h (initialData A U).grid)
      (l.store (Function.update h 29 (some (LLLCache.tagValue C : ℤ))) (reducedData A U).grid)) := by
  intro l C
  let a := sizedData A U
  let V := updated A U
  let v (i j : Fin d) := some (V i j : ℚ)
  let b := {a with v := v}
  let c := {b with gram := {b.gram with basis := C}}
  let e := {c with u := v}
  obtain ⟨size⟩ := reduce hp bg s A U fc fp fr
  obtain ⟨mul⟩ := transformPath (hp := hp) (bg := bg) s a U (sizeReductionChange A 0) (fun _ _ => rfl)
    (by intro i j; simp [a,sizedData,SizePass.stage]) fc fr
  obtain ⟨basis⟩ := copyBasisPath (hp := hp) (bg := bg) s b C
    (by intro i j; simp [b,a,sizedData,SizePass.stage,C]) fc fr
  obtain ⟨current⟩ := copyUPath (hp := hp) (bg := bg) s c V (fun _ _ => rfl) fc fr
  have rep : e.gram=Gram.stage C d := afterCopy A
  obtain ⟨hit⟩ := choose hp bg cache C e rep fc.1 fp
  have final : e=reducedData A U := by
    change ⟨e.gram,e.tables,e.u,e.v⟩=reducedData A U
    rw [rep]; rfl
  rw [← final]
  exact ⟨size.seq (mul.seq (basis.seq (current.seq hit)))⟩

def swapUCell : Text := .seq (copy (Gram.elem (vCol 20) 16) (Gram.elem (uCol 20) 18))
  (copy (Gram.elem (vCol 20) 18) (Gram.elem (uCol 20) 16))
def swapU := SizePass.rankRows.code swapUCell

private theorem setU {m d} (a : StateData m d) (i j : Fin d) (q : ℚ) :
    Function.update a.grid (.inr (.current i j)) (some q) =
      {a with u := Function.update a.u i (Function.update (a.u i) j (some q))}.grid := by
  funext k; rcases k with k|k
  · simp [StateData.grid,Function.update_apply]
  · cases k <;> simp [StateData.grid,StateData.aux,Function.update_apply]; split_ifs <;> simp_all

theorem swapUPath {p m d h} (hp : 257 < p) (bg : Store) (s : Static p m d h) (a : StateData m d)
    (V : Change d) (i j : Fin d) (iv : h 18=some (i.val : ℤ)) (jv : h 16=some (j.val : ℤ))
    (src : ∀ r c, a.v r c=some (V r c : ℚ)) (old : ∀ r c, a.u r c=some (V r c : ℚ))
    (fr : Gram.Free SizePass.rankRows h) :
    let l := layout p m d hp bg
    Nonempty (Row l h swapU a.grid {a with u := fun r c => some ((swap (α := ℤ) V i j r c : ℤ) : ℚ)}.grid) := by
  intro l
  let row (k : ℕ) (r c : Fin d) := if r.val<k then some ((swap (α := ℤ) V i j r c : ℤ) : ℚ) else a.u r c
  let S (k : ℕ) := {a with u := row k}
  have zero : S 0=a := by simp [S,row]
  have last : S d={a with u := fun r c => some ((swap (α := ℤ) V i j r c : ℤ) : ℚ)} := by
    have e : row d=fun r c => some ((swap (α := ℤ) V i j r c : ℤ) : ℚ) := by funext r c; simp [row,r.isLt]
    simp [S,e]
  rw [← zero,← last]
  apply SizePass.rankRows.run l h (fun k => (S k).grid) d swapUCell s.rank fr.1 fr.2
  intro r
  let cur := SizePass.rankRows.env h d r.val
  have sh := s.counter SizePass.rankRows (by decide) (by decide) (by decide) (by decide) d r.val
  have ix : cur 18=some (i.val : ℤ) := by simp [cur,SizePass.rankRows,Counter.env,iv]
  have jx : cur 16=some (j.val : ℤ) := by simp [cur,SizePass.rankRows,Counter.env,jv]
  have rx : cur 20=some (r.val : ℤ) := by simp [cur,SizePass.rankRows,Counter.env]
  let mid := {S r.val with u := Function.update (row r.val) r (Function.update (row r.val r) i (some (V r j : ℚ)))}
  let f := copyPath (l := l) (a := (S r.val).grid) (sh.vAt rx jx) (sh.uAt rx ix) (src r j)
  let g := copyPath (l := l) (a := mid.grid) (sh.vAt rx ix) (sh.uAt rx jx) (src r i)
  have f' : Row l cur (copy (Gram.elem (vCol 20) 16) (Gram.elem (uCol 20) 18)) (S r.val).grid mid.grid := by
    simpa only [setU] using f
  refine ⟨(f'.seq g).weaken ?_⟩
  rw [setU]; apply Gram.grid_le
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

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
