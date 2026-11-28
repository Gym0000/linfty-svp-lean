import LinftySVP.Layered.Impl.ReduceBasis.GramBindings

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Gram
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def partialVec {m} (old : Fin m → Option ℚ) (f : Fin m → ℚ) (t : ℕ) :=
  fun i : Fin m => if i.val<t then some (f i) else old i

@[simp] theorem partial_zero {m} (old : Fin m → Option ℚ) (f) : partialVec old f 0=old := by
  funext i; simp [partialVec]
@[simp] theorem partial_full {m} (old : Fin m → Option ℚ) (f) : partialVec old f m=fun i => some (f i) := by
  funext i; simp [partialVec,i.isLt]

theorem partial_step {m} (old : Fin m → Option ℚ) (f) (r : Fin m) :
    Function.update (partialVec old f r.val) r (some (f r))=partialVec old f (r.val+1) := by
  funext i
  by_cases e : i=r
  · subst i; simp [partialVec]
  · have ne : i.val≠r.val := fun eq => e (Fin.ext eq)
    have h : i.val<r.val+1 ↔ i.val<r.val := by omega
    simp [partialVec,e,h]

theorem updateRes {m d} (a : Data m d) (r : Fin m) (v : ℚ) :
    Function.update a.grid (.residual r) (some v)=
      {a with residual := Function.update a.residual r (some v)}.grid := by
  funext k; cases k <;> simp [Data.grid,Function.update_apply]
theorem updateStar {m d} (a : Data m d) (j : Fin d) (r : Fin m) (v : ℚ) :
    Function.update a.grid (.star r j) (some v)=
      {a with star := Function.update a.star j (Function.update (a.star j) r (some v))}.grid := by
  funext k; cases k <;> simp [Data.grid,Function.update_apply]
  split_ifs <;> simp_all
theorem updateSq {m d} (a : Data m d) (j : Fin d) (v : ℚ) :
    Function.update a.grid (.square j) (some v)={a with square := Function.update a.square j (some v)}.grid := by
  funext k; cases k <;> simp [Data.grid,Function.update_apply]
theorem updateRatio {m d} (a : Data m d) (v : ℚ) :
    Function.update a.grid .ratio (some v)={a with ratio := some v}.grid := by
  funext k; cases k <;> simp [Data.grid,Function.update_apply]
theorem updateProduct {m d} (a : Data m d) (v : ℚ) :
    Function.update a.grid .product (some v)={a with product := some v}.grid := by
  funext k; cases k <;> simp [Data.grid,Function.update_apply]

def DataRow {m d} (l : Layout (Key m d)) (h : Headers) (code : Text) (a b : Data m d) :=
  Nonempty (Row l h code a.grid b.grid)

def initVector (j : Port) : Text := rows.code (copy (elem (basisCol j) 20) (elem resCol 20))
def saveVector (j : Port) : Text := rows.code (copy (elem resCol 20) (elem (gsCol j) 20))

theorem row_index (h : Headers) (n : ℕ) (r : Fin n) : rows.env h n r.val 20=some (r.val : ℤ) := by
  simp [rows,Counter.env]
theorem row_keep (h : Headers) (n r : ℕ) (p : Port) (hp : p.val<20) : rows.env h n r p=h p := by
  have a : p≠20 := fun e => by subst p; change 20 < 20 at hp; omega
  have b : p≠21 := fun e => by subst p; change 21 < 20 at hp; omega
  simp [Counter.env,rows,a,b]

variable {bg : Store} {p m d : ℕ} {hp : 257<p} {h : Headers}
local notation "L" => layout p m d hp bg

theorem initVector_run (s : Static p m d h) (a : Data m d) (j : Fin d) (b : Port)
    (hb : b.val<20) (hj : h b=some (j.val : ℤ)) (free : Free rows h) :
    DataRow L h (initVector b) a {a with residual := fun r => some (a.basis r j)} := by
  let state (i : ℕ) : Data m d := {a with residual := partialVec a.residual (fun r => a.basis r j) i}
  have loop := rows.run L h (fun i => (state i).grid) m (copy (elem (basisCol b) 20) (elem resCol 20))
    s.n free.1 free.2
  apply (by simpa [state,initVector,DataRow] using loop : _ → _)
  intro r
  have st := s.counter rows (by decide) (by decide) m r.val
  have jr := (row_keep h m r b hb).trans hj
  let path := copyPath (a := (state r.val).grid) (st.basisAt (hp := hp) (bg := bg) (row_index h m r) jr)
    (st.resAt (row_index h m r)) (q := a.basis r j) rfl
  simpa only [updateRes,state,partial_step] using Nonempty.intro path

theorem saveVector_run (s : Static p m d h) (a : Data m d) (j : Fin d) (b : Port)
    (hb : b.val<20) (hj : h b=some (j.val : ℤ)) (free : Free rows h)
    (v : Fin m → ℚ) (rv : ∀ r, a.residual r=some (v r)) :
    DataRow L h (saveVector b) a {a with star := Function.update a.star j (fun r => some (v r))} := by
  let state (i : ℕ) : Data m d :=
    {a with star := Function.update a.star j (partialVec (a.star j) v i)}
  have loop := rows.run L h (fun i => (state i).grid) m (copy (elem resCol 20) (elem (gsCol b) 20))
    s.n free.1 free.2
  apply (by simpa [state,saveVector,DataRow] using loop : _ → _)
  intro r
  have st := s.counter rows (by decide) (by decide) m r.val
  let path := copyPath (a := (state r.val).grid) (st.resAt (hp := hp) (bg := bg) (row_index h m r))
    (st.starAt (row_index h m r) ((row_keep h m r b hb).trans hj)) (rv r)
  simpa [updateStar,state,partial_step,Function.update_idem] using Nonempty.intro path

end LinftySVP.Layered.Main.Impl.ReduceBasis.Gram
