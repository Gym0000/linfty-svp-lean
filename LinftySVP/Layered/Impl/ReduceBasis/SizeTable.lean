import LinftySVP.Layered.Impl.ReduceBasis.SizeColumns

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SizePass
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def stage {m d} (B : Mat m d) (cut k : ℕ) : Tables m d :=
  ⟨fun _ => none,fun j i => if j.val<k then some (sizeReductionChange B cut i j : ℚ) else none,
    fun j r => if j.val<k then some (reduceSuffix B cut r j) else none⟩

def fromCache : Text := Gram.cols.code makeColumn
def code : Text := .seq Gram.code fromCache

variable {p m d cut : ℕ} {hp : 257 < p} {bg : Store} {h : Headers}
local notation "L" => layout p m d hp bg

theorem fromCachePath (s : Static p m d cut h) (B : Mat m d) (fc : Gram.Free Gram.cols h)
    (ix : h 18=none) (fr : Gram.Free Gram.rows h) :
    let g := Gram.stage B d
    Nonempty (Row L h fromCache (image g (stage B cut 0)) (image g (stage B cut d))) := by
  intro g
  apply Gram.cols.run L h (fun k => image g (stage B cut k)) d makeColumn s.rank fc.1 fc.2
  intro j
  let hh := Gram.cols.env h d j.val
  have sj := s.counter Gram.cols (by decide) (by decide) d j.val
  have free : Gram.Free Gram.rows hh := by simpa [Gram.Free,Gram.rows,hh,Gram.cols,Counter.env] using fr
  have jv : hh 16=some (j.val : ℤ) := by simp [hh,Gram.cols,Counter.env]
  have fresh : hh 18=none := by simp [hh,Gram.cols,Counter.env,ix]
  obtain ⟨f⟩ := makeColumn_run (hp := hp) (bg := bg) sj B (stage B cut j.val) j jv fresh free
  refine ⟨f.weaken ?_⟩
  apply Gram.grid_le
  intro key q hx
  rcases key with k|k
  · exact hx
  · cases k with
    | coeff i => exact hx
    | change i t | output i t =>
      by_cases eq : t=j
      · subst t; simpa [image,stage,Tables.grid] using hx
      · have ne : t.val≠j.val := fun e => eq (Fin.ext e)
        simpa [image,stage,Tables.grid,eq,(by omega),le_iff_lt_or_eq,ne] using hx

theorem gramPath (s : Static p m d cut h) (B : Mat m d) (fc : Gram.Free Gram.cols h)
    (fp : Gram.Free Gram.prior h) (fr : Gram.Free Gram.rows h) (t : Tables m d) :
    Nonempty (Row L h Gram.code (image (Gram.Data.start B) t) (image (Gram.stage B d) t)) := by
  apply Nonempty.intro
  apply liftGram
  intro rest
  have start : Gram.Data.start B=Gram.stage B 0 := by simp [Gram.Data.start,Gram.stage]
  rw [start]
  apply Gram.cols.run _ h (fun k => (Gram.stage B k).grid) d Gram.columnStep s.rank fc.1 fc.2
  intro j
  have sj := s.toStatic.counter Gram.cols (by decide) (by decide) d j.val
  apply Gram.column_run sj B j
  · simp [Gram.cols,Counter.env]
  · simpa [Gram.Free,Gram.prior,Gram.cols,Counter.env] using fp
  · simpa [Gram.Free,Gram.rows,Gram.cols,Counter.env] using fr

theorem fullPath {p m d cut : ℕ} (hp : 257 < p) (bg : Store) (B : Mat m d) :
    Nonempty (Row (layout p m d hp bg) (headers p m d cut) code
      (image (Gram.Data.start B) (stage B cut 0)) (image (Gram.stage B d) (stage B cut d))) := by
  let s := Static.initial p m d cut
  have fc : Gram.Free Gram.cols (headers p m d cut) := ⟨rfl,rfl⟩
  have fr : Gram.Free Gram.rows (headers p m d cut) := ⟨rfl,rfl⟩
  obtain ⟨g⟩ := gramPath (hp := hp) (bg := bg) s B fc ⟨rfl,rfl⟩ fr (stage B cut 0)
  obtain ⟨r⟩ := fromCachePath (hp := hp) (bg := bg) s B fc rfl fr
  exact ⟨g.seq r⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SizePass
