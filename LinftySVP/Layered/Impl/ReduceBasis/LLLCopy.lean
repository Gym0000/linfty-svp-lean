import LinftySVP.Layered.Impl.ReduceBasis.LLLTransform

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def copyBasisCell := copy (SizePass.outputCell 20 16) (Gram.elem (Gram.basisCol 16) 20)
def copyBasis := Gram.cols.code (Gram.rows.code copyBasisCell)
def copyUCell := copy (Gram.elem (vCol 20) 16) (Gram.elem (uCol 20) 16)
def copyU := Gram.cols.code (SizePass.rankRows.code copyUCell)
def diagCell :=
  let dest := Gram.elem (uCol 20) 16
  testLess 20 16 (literal 0 dest) (testLess 16 20 (literal 0 dest) (literal 1 dest))
def identity := Gram.cols.code (SizePass.rankRows.code diagCell)

variable {p m d : ℕ} {hp : 257 < p} {bg : Store} {h : Headers}
local notation "L" => layout p m d hp bg
local notation "R" => SizePass.rankRows

theorem copyBasisPath (s : Static p m d h) (a : StateData m d) (C : Mat m d)
    (data : ∀ i j, a.tables.output j i=some (C i j)) (fc : Gram.Free Gram.cols h) (fr : Gram.Free Gram.rows h) :
    Nonempty (Row L h copyBasis a.grid {a with gram := {a.gram with basis := C}}.grid) := by
  rw [← paintA a C]
  apply (aPlane m d).tabulate L h Gram.cols Gram.rows a.grid C copyBasisCell s.rank fc
  · intro j; obtain ⟨u,v⟩ := fr
    simpa [Gram.rows,Gram.cols,Counter.env,s.n] using And.intro s.n ⟨u,v⟩
  intro j i g
  let sh := (s.counter Gram.cols (by decide) (by decide) (by decide) (by decide) d j.val).counter
    Gram.rows (by decide) (by decide) (by decide) (by decide) m i.val
  have ri := Gram.row_index (Gram.cols.env h d j.val) m i
  have cj : Gram.rows.env (Gram.cols.env h d j.val) m i.val 16=some (j.val : ℤ) := by
    simp [Gram.rows,Gram.cols,Counter.env]
  let op := (sh.toSize.outputAt (hp := hp) (bg := fun _ => none) ri cj).left (auxLayout p m d hp bg) (separated hp bg)
  let gi := ((sh.toStatic.basisAt (hp := hp) (bg := fun _ => none) ri cj).left
    (SizePass.extra p m d hp (fun _ => none)) (SizePass.separated hp _)).left (auxLayout p m d hp bg) (separated hp bg)
  have val : g (.inl (.inr (.output i j)))=some (C i j) := by
    rw [show g (.inl (.inr (.output i j)))=_ from (aPlane m d).off _ _ _ _ (by intros; simp [aPlane])]
    exact data i j
  exact ⟨copyPath op gi val⟩

theorem copyUPath (s : Static p m d h) (a : StateData m d) (V : Change d)
    (data : ∀ i j, a.v i j=some (V i j : ℚ)) (fc : Gram.Free Gram.cols h) (fr : Gram.Free R h) :
    Nonempty (Row L h copyU a.grid {a with u := fun i j => some (V i j : ℚ)}.grid) := by
  rw [← paintU a (fun i j => (V i j : ℚ))]
  apply (uPlane m d).tabulate L h Gram.cols R a.grid _ copyUCell s.rank fc
  · intro j; obtain ⟨u,v⟩ := fr
    simpa [SizePass.rankRows,Gram.cols,Counter.env,s.rank] using And.intro s.rank ⟨u,v⟩
  intro j i g
  let sh := (s.counter Gram.cols (by decide) (by decide) (by decide) (by decide) d j.val).counter
    R (by decide) (by decide) (by decide) (by decide) d i.val
  have ri : (SizePass.rankRows).env (Gram.cols.env h d j.val) d i.val 20=some (i.val : ℤ) := by simp [SizePass.rankRows,Counter.env]
  have cj : (SizePass.rankRows).env (Gram.cols.env h d j.val) d i.val 16=some (j.val : ℤ) := by simp [SizePass.rankRows,Gram.cols,Counter.env]
  have val : g (.inr (.next i j))=some (V i j : ℚ) := by
    rw [show g (.inr (.next i j))=_ from (uPlane m d).off _ _ _ _ (by intros; simp [uPlane])]
    exact data i j
  exact ⟨copyPath (sh.vAt ri cj) (sh.uAt ri cj) val⟩

theorem identityPath (s : Static p m d h) (a : StateData m d) (fc : Gram.Free Gram.cols h) (fr : Gram.Free R h) :
    Nonempty (Row L h identity a.grid {a with u := fun i j => some ((1 : Change d) i j : ℚ)}.grid) := by
  let f (i j : Fin d) := ((1 : Change d) i j : ℚ)
  rw [← paintU a f]
  apply (uPlane m d).tabulate L h Gram.cols R a.grid f diagCell s.rank fc
  · intro j; obtain ⟨u,v⟩ := fr
    simpa [SizePass.rankRows,Gram.cols,Counter.env,s.rank] using And.intro s.rank ⟨u,v⟩
  intro j i g
  let sh := (s.counter Gram.cols (by decide) (by decide) (by decide) (by decide) d j.val).counter
    R (by decide) (by decide) (by decide) (by decide) d i.val
  have ri : (SizePass.rankRows).env (Gram.cols.env h d j.val) d i.val 20=some (i.val : ℤ) := by simp [SizePass.rankRows,Counter.env]
  have cj : (SizePass.rankRows).env (Gram.cols.env h d j.val) d i.val 16=some (j.val : ℤ) := by simp [SizePass.rankRows,Gram.cols,Counter.env]
  have loc := sh.uAt (hp := hp) (bg := bg) ri cj
  apply testLess_run L _ g 20 16 _ _ ri cj
  · intro lt; have ne : i≠j := fun e => by subst i; omega
    simpa [f,Matrix.one_apply,ne,uPlane] using Nonempty.intro (literalPath (a := g) loc 0)
  · intro ge; apply testLess_run L _ g 16 20 _ _ cj ri
    · intro lt; have ne : i≠j := fun e => by subst i; omega
      simpa [f,Matrix.one_apply,ne,uPlane] using Nonempty.intro (literalPath (a := g) loc 0)
    · intro le; have eq : i=j := Fin.ext (by omega)
      simpa [f,Matrix.one_apply,eq,uPlane] using Nonempty.intro (literalPath (a := g) loc 1)

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
