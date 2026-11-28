import LinftySVP.Layered.Impl.ReduceBasis.GramRows

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Gram
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

inductive Source | basis | star

def Source.column : Source → Port → Column
  | .basis => basisCol
  | .star => gsCol
def Source.key {m d} : Source → Fin m → Fin d → Key m d
  | .basis => Key.basis
  | .star => Key.star

def axpyRow (src : Source) (j : Port) : Text :=
  .seq (binary .mul ratioCell (elem (src.column j) 20) productCell)
    (binary .sub (elem resCol 20) productCell (elem resCol 20))

def axpy (src : Source) (j : Port) : Text := rows.code (axpyRow src j)

variable {bg : Store} {p m d : ℕ} {hp : 257 < p} {h : Headers}
local notation "L" => layout p m d hp bg

theorem Source.atCell (src : Source) (s : Static p m d h) {r : Fin m} {j : Fin d} {a b : Port}
    (ra : h a=some (r.val : ℤ)) (jb : h b=some (j.val : ℤ)) :
    AtCell L h (elem (src.column b) a) (src.key r j) := by
  cases src
  · exact s.basisAt ra jb
  · exact s.starAt ra jb

theorem axpy_run (s : Static p m d h) (a : Data m d) (src : Source) (j : Fin d) (b : Port)
    (hb : b.val < 20) (hj : h b=some (j.val : ℤ)) (free : Free rows h)
    (v g : Fin m → ℚ) (q : ℚ) (rv : ∀ r, a.residual r=some (v r))
    (sg : ∀ r, a.grid (src.key r j)=some (g r)) (ratio : a.ratio=some q) (tmp : a.product=none) :
    DataRow L h (axpy src b) a {a with residual := fun r => some (v r-q*g r)} := by
  let f (r : Fin m) := v r-q*g r
  let state (n : ℕ) : Data m d := {a with residual := partialVec a.residual f n}
  have loop := rows.run L h (fun i => (state i).grid) m (axpyRow src b) s.n free.1 free.2
  apply (by simpa [state,f,axpy,DataRow] using loop : _ → _)
  intro r
  let c := rows.env h m r.val
  have st := s.counter rows (by decide) (by decide) m r.val
  have jr := (row_keep h m r b hb).trans hj
  let e := st.resAt (hp := hp) (bg := bg) (row_index h m r)
  let now := state r.val
  let prod := binaryPath (a := now.grid) .mul (st.ratioAt (hp := hp) (bg := bg)) (src.atCell st (row_index h m r) jr)
    st.productAt ratio (by (cases src <;> exact sg r))
  let mid := {now with product := some (q*g r)}
  have first : Row L c (binary .mul ratioCell (elem (src.column b) 20) productCell) now.grid mid.grid := by simpa only [Rational.Kind.value,updateProduct] using prod
  have old : mid.grid (.residual r)=some (v r) := by simp [mid,now,state,Data.grid,partialVec,rv]
  let sub := binaryPath (a := mid.grid) .sub e st.productAt e old (show mid.product=some (q*g r) from rfl)
  refine ⟨(first.seq sub).weaken ?_⟩
  apply grid_le
  intro k x hx
  rw [updateRes]
  cases k <;> simp_all [mid,now,state,Data.grid,partial_step,Rational.Kind.value,f]

end LinftySVP.Layered.Main.Impl.ReduceBasis.Gram
