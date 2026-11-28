import LinftySVP.Layered.Impl.ReduceBasis.TopFillArrayLoops
import LinftySVP.Layered.Impl.ReduceBasis.SlideDenominatorFeeV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillArray
open Algorithm Structured Kit ArrayKernel C5 Kern LLL SlideVolume

def natPrefix {n} (f : Fin n → ℕ) (k : ℕ) := ∏ i ∈ LLL.range n k, f i

theorem prefixLe {n} (f : Fin n → ℕ) (one : ∀ i, 1≤f i) (k : ℕ) :
    natPrefix f k≤∏ i, f i :=
  Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) (fun i _ _ => one i)

theorem denominatorPartial {m d} (B : Mat m d) (i : Fin m) (j : ℕ) :
    let rows := fun r : Fin m => ∏ c, (B r c).den
    natPrefix rows i.val * natPrefix (fun c => (B i c).den) j≤denominator B := by
  intro rows
  have positive (r : Fin m) : 1≤rows r :=
    Finset.one_le_prod (fun c _ => (B r c).den_pos)
  have col := prefixLe (fun c => (B i c).den) (fun c => (B i c).den_pos) j
  have all := prefixLe rows positive (i.val+1)
  have step : natPrefix rows (i.val+1)=natPrefix rows i.val*rows i := by
    simp [natPrefix,range_succ,show i∉LLL.range m i.val by simp [LLL.range],mul_comm]
  rw [step] at all
  exact (Nat.mul_le_mul_left _ col).trans all

theorem denominatorPartialBits {m d X} (B : Mat m d) (i : Fin m) (j : ℕ)
    (wide : (denominator B).size≤X) :
    bits (prefProduct (fun r : Fin m => ∏ c, ((B r c).den:ℤ)) i.val *
      prefProduct (fun c => ((B i c).den:ℤ)) j)≤X := by
  simpa only [prefProduct,natPrefix,← Nat.cast_prod,← Nat.cast_mul,Int.natAbs_natCast,
    FasterSVP.RAM.bits] using (Nat.size_le_size (denominatorPartial B i j)).trans wide

theorem denInnerB {p m d h T X} (hp : 257 < p) (bg : Store) (s : Gram.Static p m d h)
    (a : Gram.Data m d) (i : Fin m) (row : h 20=some (i.val : ℤ))
    (free : Gram.Free Gram.cols h) (x : ℤ) (xv : h 31=some x)
    (E : Env T X (Gram.layout p m d hp bg) h) (dT : d≤T)
    (wq : ∀ j, Rational.Width (a.basis i j) X)
    (wx : ∀ k, bits (x*prefProduct (fun j => ((a.basis i j).den:ℤ)) k)≤X) :
    let l := Gram.layout p m d hp bg
    BPath T X (Gram.cols.code denCell) (l.store h a.grid)
      (l.store (Function.update h 31 (some (x*∏ j, ((a.basis i j).den : ℤ)))) a.grid) (5+(9+6)*d) := by
  intro l
  let entry (j : Fin d) := ((a.basis i j).den : ℤ)
  let val (k : ℕ) := x*prefProduct entry k
  have loop := accB Gram.cols l a.grid h 31 d 9 val denCell s.rank (by decide) (by decide) (by decide) free
    (by simpa [val] using xv) E.hT dT E.hX
  apply (by simpa [entry,val] using loop : _ → _)
  intro j
  let hh := Function.update h (31 : Port) (some (val j.val))
  let cur := Gram.cols.env hh d j.val
  have sh := (updatedStatic s 31 (by decide) (val j.val)).counter Gram.cols (by decide) (by decide) d j.val
  have ri : cur 20=some (i.val : ℤ) := by simp [cur,hh,Gram.cols,Counter.env,row]
  have cj : cur 16=some (j.val : ℤ) := by simp [cur,Gram.cols,Counter.env]
  have acc : cur 31=some (val j.val) := by simp [cur,hh,Gram.cols,Counter.env]
  have E' := (E.data 31 (by decide) (val j.val)).counter Gram.cols dT j.isLt.le
  have step := multiplyB (a := a.grid) E' (sh.basisAt ri cj) (by decide) true 31 _ (a.basis i j)
    acc rfl (wx j.val) (wq j)
  simpa only [denCell,val,prod_step,mul_assoc,entry,ite_true] using step

theorem denominatorB {p m d h T X} (hp : 257 < p) (bg : Store) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (fr : Gram.Free Gram.rows h) (fc : Gram.Free Gram.cols h)
    (E : Env T X (Gram.layout p m d hp bg) h) (mT : m≤T) (dT : d≤T)
    (wq : ∀ i j, Rational.Width (a.basis i j) X) (denWidth : (denominator a.basis).size≤X) :
    let l := Gram.layout p m d hp bg
    BPath T X denCode (l.store h a.grid)
      (l.store (Function.update h 31 (some (denominator a.basis : ℤ))) a.grid) (denSteps m d) := by
  intro l
  let one := Function.update h (31 : Port) (some (1 : ℤ))
  have init := arithB (X := X) l a.grid [.lit 31 1] h (by simp [defined,Arith.ready]) E.hT
    (by simp [ArithWidths,ArithWords,bits_one]; have := E.hX; have := E.hT; have : 1≤T.size := Nat.size_pos.mpr (by omega); omega)
  let term (i : Fin m) := ∏ j, ((a.basis i j).den : ℤ)
  let val := prefProduct term
  have rowN : one 0=some (m : ℤ) := by simp [one,s.n]
  have free : Gram.Free Gram.rows one := by simpa [one,Gram.Free,Gram.rows] using fr
  have f := accB Gram.rows l a.grid one 31 m (5+(9+6)*d) val (Gram.cols.code denCell) rowN (by decide) (by decide)
    (by decide) free (by simp [one,val]) E.hT mT E.hX
  have each (i : Fin m) :
      let cur := Gram.rows.env (Function.update one (31 : Port) (some (val i.val))) m i.val
      BPath T X (Gram.cols.code denCell) (l.store cur a.grid)
        (l.store (Function.update cur 31 (some (val (i.val+1)))) a.grid) (5+(9+6)*d) := by
    intro cur
    have stat := (updatedStatic (updatedStatic s 31 (by decide) 1) 31 (by decide) (val i.val)).counter
      Gram.rows (by decide) (by decide) m i.val
    have ri : cur 20=some (i.val : ℤ) := by simp [cur,Counter.env,Gram.rows]
    have ci : Gram.Free Gram.cols cur := by
      simpa [cur,Gram.cols,Gram.rows,Gram.Free,Counter.env,one] using fc
    have acc : cur 31=some (val i.val) := by simp [cur,Gram.rows,Counter.env]
    have E' := ((E.data 31 (by decide) 1).data 31 (by decide) (val i.val)).counter Gram.rows mT i.isLt.le
    simpa only [val,prod_step,term] using denInnerB hp bg stat a i ri ci (val i.val) acc E' dT (wq i)
      (fun j => denominatorPartialBits a.basis i j denWidth)
  have done := f each
  have e : val m=(denominator a.basis : ℤ) := by simp [val,term,denominator]
  apply init.seq
  simpa [denRows,one,e,Function.update_idem,result,Arith.update,Arith.dst,Arith.val] using done

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillArray
