import LinftySVP.Layered.Impl.ReduceBasis.SizeRows

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SizePass
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def maybeReduce := testLess 16 14 .skip columnCode
def makeColumn : Text := .seq clearCoeff (.seq (Gram.initVector 16)
  (.seq maybeReduce (.seq writeChange writeResult)))

private theorem prefix_value {m d} (B : Mat m d) (r : ℕ) (j : Fin d) (lt : j.val<r) :
    col (reduceSuffix B r) j=col B j := by
  rw [reduceSuffix_col]
  have hz (i : Fin d) : suffixCorrections B r j i=0 := by simp [suffixCorrections,lt]
  funext i; simp [hz,Matrix.mulVec,dotProduct]

private theorem suffix_value {m d} (B : Mat m d) (r : ℕ) (j : Fin d) (le : ¬j.val<r) :
    col (reduceSuffix B r) j=remainder B j.val j.isLt.le (col B j) := by
  rw [reduceSuffix_col]; simp only [remainder,suffixCorrections,if_neg le]

theorem change_value {m d} (B : Mat m d) (r : ℕ) (i j : Fin d) :
    (if i=j then 1 else -(suffixCorrections B r j i : ℚ))=(sizeReductionChange B r i j : ℚ) := by
  by_cases eq : i=j
  · subst i; simp [sizeReductionChange,suffixCorrections_supported B r j j le_rfl]
  · simp [sizeReductionChange,Matrix.one_apply,eq]

variable {p m d r : ℕ} {hp : 257 < p} {bg : Store} {h : Headers}
local notation "L" => layout p m d hp bg

theorem reduceIf_run (s : Static p m d r h) (B : Mat m d) (t : Tables m d) (j : Fin d)
    (jv : h 16=some (j.val : ℤ)) (fresh : h 18=none) (free : Gram.Free Gram.rows h) :
    let g := Gram.stage B d
    let init := {g with residual := fun i => some (B i j)}
    let out := {g with residual := fun i => some (reduceSuffix B r i j)}
    Nonempty (Row L h maybeReduce (image init {t with coeff := fun _ => some 0})
      (image out {t with coeff := fun i => some ((suffixCorrections B r j i : ℤ) : ℚ)})) := by
  intro g init out
  apply testLess_run L h _ 16 14 (j.val : ℤ) (r : ℤ) jv s.threshold
  · intro less
    have lt : j.val<r := by exact_mod_cast less
    have entry (i : Fin m) : reduceSuffix B r i j=B i j := congrFun (prefix_value B r j lt) i
    simpa [out,init,entry,suffixCorrections,lt] using Nonempty.intro (Path.skip ((layout p m d hp bg).store h (image init {t with coeff := fun _ => some 0})))
  · intro large
    have le : ¬j.val<r := by exact_mod_cast large
    have cert := coefficients_run hp bg s free j.val j.isLt.le jv fresh init {t with coeff := fun _ => some 0}
      (col B j) (fun _ => rfl) (by intro i _ x; simp [init,g,Gram.stage,i.isLt])
      (by intro i _; simp [init,g,Gram.stage,i.isLt]) ⟨rfl,rfl⟩
    have val (x : Fin m) : reduceSuffix B r x j=remainder B j.val j.isLt.le (col B j) x :=
      congrFun (suffix_value B r j le) x
    simpa only [out,init,g,Gram.stage,recorded_from_zero,val,suffixCorrections,if_neg le] using cert

theorem makeColumn_run (s : Static p m d r h) (B : Mat m d) (t : Tables m d) (j : Fin d)
    (jv : h 16=some (j.val : ℤ)) (fresh : h 18=none) (free : Gram.Free Gram.rows h) :
    let g := Gram.stage B d
    let out : Tables m d := ⟨fun _ => none,
      Function.update t.change j (fun i => some (sizeReductionChange B r i j : ℚ)),
      Function.update t.output j (fun i => some (reduceSuffix B r i j))⟩
    Nonempty (Row L h makeColumn (image g t) (image g out)) := by
  intro g out
  let t₀ := {t with coeff := fun _ => some 0}
  let t₁ := {t with coeff := fun i => some (suffixCorrections B r j i : ℚ)}
  let g₁ := {g with residual := fun i => some (reduceSuffix B r i j)}
  let t₂ := {t₁ with change := Function.update t.change j (fun i => some (if i=j then 1 else -(suffixCorrections B r j i : ℚ)))}
  obtain ⟨clear⟩ := clear_run (hp := hp) (bg := bg) s g t free
  let load := liftGram bg t₀ (fun rest => Gram.initVector_run (hp := hp) (bg := rest) s.toStatic g j 16 (by decide) jv free)
  obtain ⟨trySize⟩ := reduceIf_run (hp := hp) (bg := bg) s B t j jv fresh free
  obtain ⟨change⟩ := writeChange_run (hp := hp) (bg := bg) s g₁ t₁ j jv free (suffixCorrections B r j) (fun _ => rfl)
  obtain ⟨output⟩ := writeResult_run (hp := hp) (bg := bg) s g₁ t₂ j jv free (col (reduceSuffix B r) j) (fun _ => rfl)
  refine ⟨(clear.seq (load.seq (trySize.seq (change.seq output)))).weaken ?_⟩
  apply Gram.grid_le
  intro k q hx
  rcases k with k|k
  · cases k <;> simp_all [image,g₁,g,Gram.stage,Gram.Data.grid]
  · cases k <;> simp_all [image,Tables.grid,out,t₂,t₁,change_value,col]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SizePass
