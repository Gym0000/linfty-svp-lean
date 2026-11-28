import LinftySVP.Layered.Impl.ReduceBasis.LLLLayout

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def vPlane (m d : ℕ) : Plane (Key m d) d d where
  key i j := .inr (.next i j)
  inj := by intro i j k t e; simpa using e
def uPlane (m d : ℕ) : Plane (Key m d) d d where
  key i j := .inr (.current i j)
  inj := by intro i j k t e; simpa using e
def aPlane (m d : ℕ) : Plane (Key m d) m d where
  key i j := .inl (.inl (.basis i j))
  inj := by intro i j k t e; simpa using e

def multiplyEntry := dot 1 (uCol 20) (rCol 16) (Gram.elem (vCol 20) 16)
def multiply := Gram.cols.code (SizePass.rankRows.code multiplyEntry)

variable {p m d : ℕ} {hp : 257 < p} {bg : Store} {h : Headers}
local notation "L" => layout p m d hp bg

theorem paintV (a : StateData m d) (f : Fin d → Fin d → ℚ) :
    (vPlane m d).paint a.grid f (d*d)={a with v := fun i j => some (f i j)}.grid := by
  funext k
  rcases k with k|k
  · rw [Plane.off]; rfl; intros; simp [vPlane]
  · cases k with
    | current i j | workspace i => rw [Plane.off]; rfl; intros; simp [vPlane]
    | next i j => exact ((vPlane m d).atKey a.grid f (d*d) i j).trans (if_pos (ordinal_lt ..))

theorem paintU (a : StateData m d) (f : Fin d → Fin d → ℚ) :
    (uPlane m d).paint a.grid f (d*d)={a with u := fun i j => some (f i j)}.grid := by
  funext k
  rcases k with k|k
  · rw [Plane.off]; rfl; intros; simp [uPlane]
  · cases k with
    | next i j | workspace i => rw [Plane.off]; rfl; intros; simp [uPlane]
    | current i j => exact ((uPlane m d).atKey a.grid f (d*d) i j).trans (if_pos (ordinal_lt ..))

theorem paintA (a : StateData m d) (f : Mat m d) :
    (aPlane m d).paint a.grid (fun i j => f i j) (d*m)={a with gram := {a.gram with basis := f}}.grid := by
  funext k
  rcases k with (k|k)|k
  · cases k with
    | basis i j => exact ((aPlane m d).atKey a.grid f (d*m) i j).trans (if_pos (ordinal_lt ..))
    | _ => rw [Plane.off]; rfl; intros; simp [aPlane]
  all_goals rw [Plane.off]; rfl; intros; simp [aPlane]

theorem transformPath (s : Static p m d h) (a : StateData m d) (U R : Change d)
    (uData : ∀ i j, a.u i j=some (U i j : ℚ)) (rData : ∀ i j, a.tables.change j i=some (R i j : ℚ))
    (fc : Gram.Free Gram.cols h) (fr : Gram.Free SizePass.rankRows h) :
    Nonempty (Row L h multiply a.grid {a with v := fun i j => some (combine U R i j : ℚ)}.grid) := by
  let plane := vPlane m d
  let f (i j : Fin d) := (combine U R i j : ℚ)
  rw [← paintV a f]
  apply plane.tabulate L h Gram.cols SizePass.rankRows a.grid f multiplyEntry s.rank fc
  · intro j
    obtain ⟨r₁,r₂⟩ := fr
    simpa [SizePass.rankRows,Gram.cols,Counter.env,s.rank] using And.intro s.rank ⟨r₁,r₂⟩
  intro j i g
  let sh := (s.counter Gram.cols (by decide) (by decide) (by decide) (by decide) d j.val).counter
    SizePass.rankRows (by decide) (by decide) (by decide) (by decide) d i.val
  have ri : SizePass.rankRows.env (Gram.cols.env h d j.val) d i.val 20=some (i.val : ℤ) := by simp [SizePass.rankRows,Counter.env]
  have cj : SizePass.rankRows.env (Gram.cols.env h d j.val) d i.val 16=some (j.val : ℤ) := by
    simp [SizePass.rankRows,Gram.cols,Counter.env]
  have left (k : Fin d) : g (.inr (.current i k))=some (U i k : ℚ) := by
    rw [show g (.inr (.current i k))=_ from plane.off _ _ _ _ (by intros; simp [plane,vPlane])]
    exact uData i k
  have right (k : Fin d) : g (.inl (.inr (.change k j)))=some (R k j : ℚ) := by
    rw [show g (.inl (.inr (.change k j)))=_ from plane.off _ _ _ _ (by intros; simp [plane,vPlane])]
    exact rData k j
  let call := dotPath (l := L) (a := g) 1 sh.rank (sh.uView ri) (sh.rView cj) (sh.vAt ri cj)
    (fun k => (U i k : ℚ)) (fun k => (R k j : ℚ)) left right
  have val : (fun k => (U i k : ℚ)) ⬝ᵥ (fun k => (R k j : ℚ))=f i j := by
    simp [f,combine,Matrix.mul_apply,dotProduct]
  exact ⟨val ▸ call⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
