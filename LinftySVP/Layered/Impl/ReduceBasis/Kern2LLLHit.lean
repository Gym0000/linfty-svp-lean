import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLPass

/-! The LLL swap branch `LLL.onHit` (header update, basis column swap
`LLL.swapCode`, change column swap `LLL.swapU`) as a bounded path on the
real header states (the ledger words are never pointer ports, so only the
entry ports need address bounds: `EntryOK`). -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 Kern
open private LLL.updateBasis LLL.progress from LinftySVP.Layered.Impl.ReduceBasis.LLLSwap
open private LLL.setU from LinftySVP.Layered.Impl.ReduceBasis.LLLIteration
open private Gram.limitKey from LinftySVP.Layered.Impl.ReduceBasis.GramContract

/-- `LLL.swapU`: columns `i` and `j` of the next change into the current one. -/
theorem swapUT {T X p m d : ℕ} (hp : 257<p) (bg : Store) {h : Headers} (sh : LLL.Shape p m d h)
    (a : LLL.StateData m d) (V : Change d) (i j : Fin d) (iv : h 18=some (i.val : ℤ)) (jv : h 16=some (j.val : ℤ))
    (src : ∀ r c, a.v r c=some (V r c : ℚ)) (old : ∀ r c, a.u r c=some (V r c : ℚ))
    (fr : Gram.Free SizePass.rankRows h)
    (hd : 0<d) (lim : LLL.limit p m d ≤ T) (hX : T.size ≤ X) (wV : ∀ r c, Rational.Width (V r c : ℚ) X) :
    TPath T X LLL.swapU ((LLL.layout p m d hp bg).store h a.grid)
      ((LLL.layout p m d hp bg).store h {a with u := fun r c => some ((LLL.swap (α := ℤ) V i j r c : ℤ) : ℚ)}.grid) := by
  obtain ⟨hT,dT⟩ := limit_bounds hp lim
  let l := LLL.layout p m d hp bg
  have s := sh.static
  have lay := (lllEnv (hp := hp) (bg := bg) (X := X) hd lim hX).lay
  let row (k : ℕ) (r c : Fin d) := if r.val<k then some ((LLL.swap (α := ℤ) V i j r c : ℤ) : ℚ) else a.u r c
  let S (k : ℕ) := {a with u := row k}
  have zero : S 0=a := by simp [S,row]
  have last : S d={a with u := fun r c => some ((LLL.swap (α := ℤ) V i j r c : ℤ) : ℚ)} := by
    have e : row d=fun r c => some ((LLL.swap (α := ℤ) V i j r c : ℤ) : ℚ) := by funext r c; simp [row,r.isLt]
    simp [S,e]
  rw [← zero,← last]
  refine TPath.ofB (counterB SizePass.rankRows l h (fun k => (S k).grid) d LLL.swapUCell 32 s.rank fr.1 fr.2 hT
    (by omega) hX ?_)
  intro r
  let cur := SizePass.rankRows.env h d r.val
  have sh2 := s.counter SizePass.rankRows (by decide) (by decide) (by decide) (by decide) d r.val
  have ix : cur 18=some (i.val : ℤ) := by simp [cur,SizePass.rankRows,Counter.env,iv]
  have jx : cur 16=some (j.val : ℤ) := by simp [cur,SizePass.rankRows,Counter.env,jv]
  have rx : cur 20=some (r.val : ℤ) := by simp [cur,SizePass.rankRows,Counter.env]
  have same : LLL.Agrees h cur := by
    intro q hq
    have n20 : q≠20 := by rintro rfl; simp [LLL.Fixed] at hq
    have n21 : q≠21 := by rintro rfl; simp [LLL.Fixed] at hq
    simp [cur,SizePass.rankRows,Counter.env,Function.update_apply,n20,n21]
  have ok (base : Port) (fb : LLL.Fixed base) (sb : LLL.ShapeSlot base) (col : Port) (c : Fin d)
      (hc : cur col=some (c.val : ℤ)) (e : Entry) (ee : e=⟨base,2,col,20⟩) : EntryOK T cur e := by
    subst ee
    intro q z hq hz
    rcases hq with rfl|rfl|rfl|rfl
    · exact shapeEntry hd lim sh _ fb sb cur same z hz
    · exact shapeEntry hd lim sh _ (by simp [LLL.Fixed]) (by simp [LLL.ShapeSlot]) cur same z hz
    · rw [hc] at hz; obtain rfl := Option.some.inj hz; exact ⟨c.val,rfl,by have := c.isLt; omega⟩
    · rw [rx] at hz; obtain rfl := Option.some.inj hz; exact ⟨r.val,rfl,by have := r.isLt; omega⟩
  have v35 : LLL.Fixed 35 := by simp [LLL.Fixed]
  have s35 : LLL.ShapeSlot 35 := by simp [LLL.ShapeSlot]
  have v34 : LLL.Fixed 34 := by simp [LLL.Fixed]
  have s34 : LLL.ShapeSlot 34 := by simp [LLL.ShapeSlot]
  let mid := {S r.val with u := Function.update (row r.val) r (Function.update (row r.val r) i (some (V r j : ℚ)))}
  have f := copyE (a := (S r.val).grid) lay hX (ok 35 v35 s35 16 j jx (Gram.elem (LLL.vCol 20) 16) rfl) (ok 34 v34 s34 18 i ix (Gram.elem (LLL.uCol 20) 18) rfl) (sh2.vAt rx jx) (sh2.uAt rx ix)
    (src r j) (wV r j)
  have g := copyE (a := mid.grid) lay hX (ok 35 v35 s35 18 i ix (Gram.elem (LLL.vCol 20) 18) rfl) (ok 34 v34 s34 16 j jx (Gram.elem (LLL.uCol 20) 16) rfl)
    (sh2.vAt rx ix) (sh2.uAt rx jx) (src r i) (wV r i)
  have f' : BRow T X l cur (copy (Gram.elem (LLL.vCol 20) 16) (Gram.elem (LLL.uCol 20) 18)) (S r.val).grid mid.grid 16 := by
    simpa only [LLL.setU] using f
  refine ((f'.seq g).weaken ?_).mono (by norm_num)
  rw [LLL.setU]; apply Gram.grid_le
  clear ok same f g f'
  intro key z hz; rcases key with key|key
  · exact hz
  · cases key with
    | current t c =>
      by_cases eq : t=r
      · subst t; by_cases ci : c=i <;> by_cases cj : c=j <;>
          simp_all [mid,S,row,LLL.StateData.grid,LLL.StateData.aux,Function.update_apply,LLL.swap,Equiv.swap_apply_def]
      · have ne : t.val≠r.val := fun e => eq (Fin.ext e)
        have iff : t.val<r.val+1 ↔ t.val<r.val := by omega
        simpa [mid,S,row,LLL.StateData.grid,LLL.StateData.aux,Function.update_apply,eq,iff,le_iff_lt_or_eq,ne] using hz
    | _ => exact hz

/-- `LLL.swapCode` on the Gram part of the arena: basis columns `i`, `j`. -/
theorem swapCodeT {T X p m d : ℕ} (hp : 257<p) (bg : Store) {h : Headers} (sh : LLL.Shape p m d h)
    (a : Gram.Data m d) (i j : Fin d) (iv : h 18=some (i.val : ℤ)) (jv : h 16=some (j.val : ℤ))
    (free : Gram.Free Gram.rows h) (unused : a.ratio=none)
    (hd : 0<d) (lim : LLL.limit p m d ≤ T) (hX : T.size ≤ X) (mT : m ≤ T)
    (wB : ∀ r c, Rational.Width (a.basis r c) X) :
    TPath T X LLL.swapCode ((Gram.layout p m d hp bg).store h a.grid)
      ((Gram.layout p m d hp bg).store h {a with basis := LLL.swap a.basis i j}.grid) := by
  obtain ⟨hT,dT⟩ := limit_bounds hp lim
  let l := Gram.layout p m d hp bg
  have s := sh.static.toStatic
  have glim : Gram.limit p m d ≤ T := by
    have u := lim
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC at u
    omega
  have lay : ∀ k, l.addr k+2 ≤ T := by
    intro k; have b := Gram.limitKey hp k; change (Gram.layout p m d hp).addr k+2≤T; omega
  let S (k : ℕ) := {a with basis := LLL.progress a.basis i j k}
  have z : LLL.progress a.basis i j 0=a.basis := by funext r c; simp [LLL.progress]
  have full : LLL.progress a.basis i j m=LLL.swap a.basis i j := by funext r c; simp [LLL.progress,r.isLt]
  have step : ∀ r : Fin m, BRow T X l (Gram.rows.env h m r.val) LLL.swapRow (S r.val).grid (S (r.val+1)).grid 48 := by
    intro r
    have sh2 := s.counter Gram.rows (by decide) (by decide) m r.val
    have hx := Gram.row_index h m r
    have i18 := (Gram.row_keep h m r 18 (by decide)).trans iv
    have j16 := (Gram.row_keep h m r 16 (by decide)).trans jv
    have x := sh2.basisAt (hp := hp) (bg := bg) hx i18
    have y := sh2.basisAt (hp := hp) (bg := bg) hx j16
    let cur := Gram.rows.env h m r.val
    have same : LLL.Agrees h cur := by
      intro q hq
      have n20 : q≠20 := by rintro rfl; simp [LLL.Fixed] at hq
      have n21 : q≠21 := by rintro rfl; simp [LLL.Fixed] at hq
      simp [cur,Gram.rows,Counter.env,n20,n21]
    have okB (col : Port) (c : Fin d) (hc : cur col=some (c.val : ℤ)) :
        EntryOK T cur (Gram.elem (Gram.basisCol col) 20) := by
      intro q zz hq hz
      simp only [Gram.elem,Gram.basisCol] at hq
      rcases hq with rfl|rfl|rfl|rfl
      · exact shapeEntry hd lim sh _ (by simp [LLL.Fixed]) (by simp [LLL.ShapeSlot]) cur same zz hz
      · exact shapeEntry hd lim sh _ (by simp [LLL.Fixed]) (by simp [LLL.ShapeSlot]) cur same zz hz
      · have hx' : cur 20=some (r.val : ℤ) := hx
        rw [hx'] at hz; obtain rfl := Option.some.inj hz; exact ⟨r.val,rfl,by have := r.isLt; omega⟩
      · rw [hc] at hz; obtain rfl := Option.some.inj hz; exact ⟨c.val,rfl,by have := c.isLt; omega⟩
    have okR : EntryOK T cur Gram.ratioCell := by
      intro q zz hq hz
      simp only [Gram.ratioCell] at hq
      rcases hq with rfl|rfl|rfl|rfl <;>
        exact shapeEntry hd lim sh _ (by simp [LLL.Fixed]) (by simp [LLL.ShapeSlot]) cur same zz hz
    let now := S r.val
    let mid := {now with ratio := some (a.basis r i)}
    let B₁ := Function.update now.basis r (Function.update (now.basis r) i (a.basis r j))
    let next := {mid with basis := B₁}
    have val (k : Fin d) : now.basis r k=a.basis r k := by simp [now,S,LLL.progress]
    have f := copyE (a := now.grid) lay hX (okB 18 i i18) okR x sh2.ratioAt
      (show now.grid (.basis r i)=some (a.basis r i) from congrArg some (val i)) (wB r i)
    have g := copyE (a := mid.grid) lay hX (okB 16 j j16) (okB 18 i i18) y x
      (show mid.grid (.basis r j)=some (a.basis r j) from congrArg some (val j)) (wB r j)
    have u := copyE (a := next.grid) lay hX okR (okB 16 j j16) sh2.ratioAt y
      (show next.ratio=some (a.basis r i) from rfl) (wB r i)
    have f' : BRow T X l cur (copy (Gram.elem (Gram.basisCol 18) 20) Gram.ratioCell) now.grid mid.grid 16 := by
      simpa only [Gram.updateRatio] using f
    have g' : BRow T X l cur (copy (Gram.elem (Gram.basisCol 16) 20) (Gram.elem (Gram.basisCol 18) 20))
        mid.grid next.grid 16 := by
      simpa only [LLL.updateBasis] using g
    refine ((f'.seq (g'.seq u)).weaken ?_).mono (by norm_num)
    rw [LLL.updateBasis]
    apply Gram.grid_le
    clear okB okR same f g u f' g'
    intro k q hk
    cases k with
    | basis t c =>
      by_cases e : t=r
      · subst t
        by_cases ci : c=i <;> by_cases cj : c=j <;>
          simp_all [Gram.Data.grid,Function.update,next,mid,B₁,now,S,LLL.progress,LLL.swap,Equiv.swap_apply_def]
      · have ne : t.val≠r.val := fun eq => e (Fin.ext eq)
        have iff : t.val < r.val+1 ↔ t.val < r.val := by omega
        simpa [Gram.Data.grid,Function.update,next,mid,B₁,now,S,LLL.progress,e,iff,le_iff_lt_or_eq,ne] using hk
    | _ => simp_all [Gram.Data.grid,S,next,mid,now]
  have loop := counterB Gram.rows l h (fun k => (S k).grid) m LLL.swapRow 48 s.n free.1 free.2 hT mT hX step
  have e0 : (S 0).grid=a.grid := by simp [S,z]
  have em : (S m).grid={a with basis := LLL.swap a.basis i j}.grid := by simp [S,full]
  rw [e0,em] at loop
  exact TPath.ofB loop

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern2
