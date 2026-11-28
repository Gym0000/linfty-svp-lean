import LinftySVP.Layered.Impl.ReduceBasis.SlideBlockLayout
import LinftySVP.Layered.Impl.ReduceBasis.ArrayLifting
import LinftySVP.Layered.Impl.ReduceBasis.ArraySpill
import LinftySVP.Layered.Impl.ReduceBasis.ArrayReturn

/-! Materialize every column of the total C5 block, including zero columns
past the input rank. No out-of-range projection reads an input word. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideBlock
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def writeCell (valid : Bool) : Text :=
  if valid then copy (Gram.elem Gram.resCol 20) dest else literal 0 dest

variable {p m d start len : ℕ} {hp : 257<p} {bg : Store} {h : Headers}
local notation "L" => layout p m d len hp bg

theorem writePath (s : Static p m d start len h) (g : Gram.Data m d) (t : Grid (Fin m × Fin len))
    (j : Fin len) (f : Point m) (valid : Bool) (outCol : h 26=some (j.val : ℤ))
    (free : Gram.Free Gram.rows h)
    (read : valid=true → ∀ r, g.residual r=some (f r)) (zero : valid=false → f=0) :
    Nonempty (Row L h (Gram.rows.code (writeCell valid)) (Sum.elim g.grid t)
      (Sum.elim g.grid (rowsStage t j f m))) := by
  have loop := Gram.rows.run L h (fun k => Sum.elim g.grid (rowsStage t j f k)) m (writeCell valid)
    s.n free.1 free.2
  apply (by simpa only [rows_zero] using loop : _ → _)
  intro r
  let S := Sum.elim g.grid (rowsStage t j f r.val)
  let sh := s.counter Gram.rows (by decide) (by decide) m r.val
  have ix := Gram.row_index h m r
  let out := targetAt (hp := hp) (bg := bg) sh r j ix (by simp [Gram.rows,Counter.env,outCol])
  rw [← rows_step,← patch]
  cases valid with
  | false =>
    rw [congrFun (zero rfl) r]; exact ⟨literalPath (a := S) out 0⟩
  | true =>
    let src := (sh.toStatic.resAt (hp := hp) (bg := fun _ => none) ix).left
      (extra p m d len hp bg) (separated hp bg)
    exact ⟨copyPath (a := S) src out (read rfl r)⟩

def inside : Text := .seq (Gram.projection Gram.cutoff) (Gram.rows.code (writeCell true))
def outside : Text := Gram.rows.code (writeCell false)
def fillCol : Text := .seq (ArrayKernel.arithmetic [.add 16 22 26]) (testLess 16 1 inside outside)
def code : Text := .seq Gram.code (cols.code fillCol)

private theorem columnPath (B : Mat m d) (j : Fin len) :
    let H := cols.env (headers p m d start len) len j.val
    let g := Gram.stage B d
    let A := C5.block B start len
    Nonempty (Row L H fillCol (Sum.elim g.grid (stage A j.val)) (Sum.elim g.grid (stage A (j.val+1)))) := by
  intro H g A
  let t := stage A j.val
  let H' := Function.update H (16 : Port) (some ((start+j.val : ℕ) : ℤ))
  have s : Static p m d start len H := (initial p m d start len).counter cols (by decide) (by decide) len j.val
  have cj : H 26=some (j.val : ℤ) := by simp [H,cols,Counter.env]
  have st : Static p m d start len H' := by
    constructor
    · constructor <;> rfl
    all_goals rfl
  have src : H' 16=some ((start+j.val : ℕ) : ℤ) := Function.update_self ..
  have ok : defined [.add 16 22 26] H := by simp [defined,Arith.ready,s.beginAt,cj]
  obtain ⟨setup⟩ := arithPath L (Sum.elim g.grid t) [.add 16 22 26] H ok
  have setup' : Path (ArrayKernel.arithmetic [.add 16 22 26]) ((L).store H (Sum.elim g.grid t))
      ((L).store H' (Sum.elim g.grid t)) := by
    simpa [H',result,Arith.update,Arith.dst,Arith.val,s.beginAt,cj] using setup
  apply scope L L H 16 _ rfl setup'
  apply Classical.choice
  apply testLess_run L H' _ 16 1 _ _ src st.rank
  · intro lt
    have good : start+j.val<d := by exact_mod_cast lt
    let i : Fin d := ⟨_,good⟩
    let f := col A j
    let g' := {g with residual := fun r => some (f r)}
    have go (rest : Store) : Gram.DataRow (Gram.layout p m d hp rest) H' (Gram.projection Gram.cutoff) g g' := by
      have eq : f=Gram.projectedPrefix g.basis (col g.basis i) start := Gram.projected_block B start len j good
      dsimp only [g']
      rw [eq]
      apply Gram.projection_run st.toStatic g i start (by omega) Gram.cutoff rfl rfl st.beginAt src
        ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
      · intro k _ r; simp [g,Gram.stage]
      · intro k _; simp [g,Gram.stage]
    obtain ⟨proj⟩ := liftLeft (Gram.layout p m d hp) (extra p m d len hp bg) (separated hp bg) t go
    obtain ⟨write⟩ := writePath (hp := hp) (bg := bg) st g' t j f true cj ⟨rfl,rfl⟩
      (fun _ _ => rfl) (by intro h; cases h)
    refine ⟨(proj.seq write).weaken ?_⟩
    rw [← rows_full A j]
    apply Gram.grid_le
    intro key z hz; rcases key with k|k
    · cases k <;> first | exact hz | contradiction
    · exact hz
  · intro le
    have bad : ¬start+j.val<d := by exact_mod_cast le
    have zero : col A j=0 := by funext r; simp [A,col,C5.block,bad]
    rw [← rows_full A j]
    exact writePath st g t j (col A j) false cj ⟨rfl,rfl⟩ (by intro h; cases h) (fun _ => zero)

def input {m d len} (B : Mat m d) : Grid (Key m d len) := Sum.elim (Gram.Data.start B).grid (fun _ => none)
def output {m d} (B : Mat m d) (start len : ℕ) : Grid (Key m d len) :=
  Sum.elim (Gram.stage B d).grid (stage (C5.block B start len) len)

theorem bodyPath (B : Mat m d) :
    Nonempty (Row L (headers p m d start len) code (input B) (output B start len)) := by
  let H := headers p m d start len
  let t := stage (C5.block B start len) 0
  have s := initial p m d start len
  have gs (rest : Store) : Gram.DataRow (Gram.layout p m d hp rest) H Gram.code (Gram.Data.start B) (Gram.stage B d) := by
    rw [show Gram.Data.start B=Gram.stage B 0 by simp [Gram.Data.start,Gram.stage]]
    apply Gram.cols.run _ H (fun k => (Gram.stage B k).grid) d Gram.columnStep s.rank rfl rfl
    intro j
    apply Gram.column_run (s.toStatic.counter Gram.cols (by decide) (by decide) d j.val) B j
    · simp [Gram.cols,Counter.env]
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  obtain ⟨first⟩ := liftLeft (Gram.layout p m d hp) (extra p m d len hp bg) (separated hp bg) t gs
  have loop := cols.run L H (fun k => Sum.elim (Gram.stage B d).grid (stage (C5.block B start len) k))
    len fillCol s.count rfl rfl (columnPath (hp := hp) (bg := bg) B)
  exact ⟨first.seq (Classical.choice loop)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideBlock
