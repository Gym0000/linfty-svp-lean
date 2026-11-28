import LinftySVP.Layered.Impl.ReduceBasis.GramProjection

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Gram
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def columnStep : Text := .seq (projection prior) (.seq (saveVector 16) (dot 0 (gsCol 16) (gsCol 16) (sqCell 16)))
def code : Text := cols.code columnStep

def stage {m d} (B : Mat m d) (k : ℕ) : Data m d :=
  ⟨B,fun j r => if j.val<k then some (rationalGS B j r) else none,
    fun j => if j.val<k then some (gsSq B j) else none,fun _ => none,none,none⟩

theorem column_run {bg : Store} {p m d : ℕ} {hp : 257 < p} {h : Headers} (s : Static p m d h)
    (B : Mat m d) (j : Fin d) (jv : h 16=some (j.val : ℤ)) (fp : Free prior h) (fr : Free rows h) :
    DataRow (layout p m d hp bg) h columnStep (stage B j.val) (stage B (j.val+1)) := by
  let a := stage B j.val
  let v := rationalGS B j
  let res := {a with residual := fun r => some (v r)}
  let stars := {res with star := Function.update a.star j (fun r => some (v r))}
  obtain ⟨proj⟩ := projection_run (hp := hp) (bg := bg) s a j j.val j.isLt.le prior rfl rfl jv jv fp fr ⟨rfl,rfl⟩
    (by intro i hi r; simp [a,stage,show i<j from hi]) (by intro i hi; simp [a,stage,show i<j from hi])
  have first : Row (layout p m d hp bg) h (projection prior) a.grid res.grid := by
    simpa only [res,v,a,stage,projected_column] using proj
  obtain ⟨save⟩ := saveVector_run (hp := hp) (bg := bg) s res j 16 (by decide) jv fr v (fun _ => rfl)
  have colOK (i : Fin m) : stars.grid (.star i j)=some (v i) := by simp [stars,Data.grid]
  let norm := dotPath (a := stars.grid) 0 s.n (s.starView (hp := hp) (bg := bg) jv) (s.starView jv) (s.sqAt jv)
    v v colOK colOK
  refine ⟨(first.seq (save.seq norm)).weaken ?_⟩
  rw [updateSq]
  apply grid_le
  intro k q hq
  cases k with
  | basis r i => exact hq
  | residual r | ratio | product => simp [stage,Data.grid] at hq
  | star r i =>
    by_cases eq : i=j
    · subst i; simpa [stage,Data.grid,stars,v] using hq
    · have ne : i.val≠j.val := fun e => eq (Fin.ext e)
      simpa [stage,Data.grid,stars,res,a,eq,(by omega),le_iff_lt_or_eq,ne] using hq
  | square i =>
    by_cases eq : i=j
    · subst i; simpa [stage,Data.grid,stars,v,norm_dot] using hq
    · have ne : i.val≠j.val := fun e => eq (Fin.ext e)
      simpa [stage,Data.grid,stars,res,a,eq,(by omega),le_iff_lt_or_eq,ne] using hq

theorem tablePathWith (bg : Store) (p : ℕ) (hp : 257 < p) {m d} (B : Mat m d) :
    DataRow (layout p m d hp bg) (headers p m d) code (Data.start B) (stage B d) := by
  let h := headers p m d
  have s := Static.initial p m d
  have start : Data.start B=stage B 0 := by simp [Data.start,stage]
  rw [start]
  apply cols.run (layout p m d hp bg) h (fun k => (stage B k).grid) d columnStep s.rank rfl rfl
  intro j
  have st := s.counter cols (by decide) (by decide) d j.val
  apply column_run st B j
  · simp [cols,Counter.env]
  · constructor <;> rfl
  · constructor <;> rfl

theorem tablePath (p : ℕ) (hp : 257 < p) {m d} (B : Mat m d) :
    DataRow (layout p m d hp) (headers p m d) code (Data.start B) (stage B d) :=
  tablePathWith (fun _ => none) p hp B

noncomputable def tableTrace (p : ℕ) (hp : 257 < p) {m d} (B : Mat m d) :=
  Classical.choice (tablePath p hp B)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Gram
