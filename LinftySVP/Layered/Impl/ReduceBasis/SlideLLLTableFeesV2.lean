import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLWidthChargesV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideIntegerProductFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit ArrayKernel C5 SlideArrayCost LLL Preprocessing FasterSVP.GDD26
def tableFee (m d cell : ℕ) := 5+(5+(cell+6)*m+6)*d

variable {p m d : ℕ} {hp : 257 < p} {bg : Store} {h : Headers}
local notation "L" => LLL.layout p m d hp bg
local notation "R" => SizePass.rankRows

theorem copyBasisPaid (s : Static p m d h) (a : StateData m d) (C : Mat m d)
    (data : ∀ i j, a.tables.output j i=some (C i j)) (fc : Gram.Free Gram.cols h) (fr : Gram.Free Gram.rows h) :
    Within copyBasis ((L).store h a.grid) ((L).store h {a with gram := {a.gram with basis := C}}.grid) (tableFee m d 16) := by
  rw [← paintA a C]
  apply SlideArrayCost.tabulate (aPlane m d) L h Gram.cols Gram.rows a.grid C copyBasisCell 16 s.rank fc
  · intro j; obtain ⟨u,v⟩ := fr
    simpa [Gram.rows,Gram.cols,Counter.env,s.n] using And.intro s.n ⟨u,v⟩
  intro j i g _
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
  exact Within.ofStraight ⟨copyPath op gi val⟩ (show SlideStraightCost.price copyBasisCell=some 16 from rfl)

theorem copyUPaid (s : Static p m d h) (a : StateData m d) (V : Change d)
    (data : ∀ i j, a.v i j=some (V i j : ℚ)) (fc : Gram.Free Gram.cols h) (fr : Gram.Free R h) :
    Within copyU ((L).store h a.grid) ((L).store h {a with u := fun i j => some (V i j : ℚ)}.grid) (tableFee d d 16) := by
  rw [← paintU a (fun i j => (V i j : ℚ))]
  apply SlideArrayCost.tabulate (uPlane m d) L h Gram.cols R a.grid _ copyUCell 16 s.rank fc
  · intro j; obtain ⟨u,v⟩ := fr
    simpa [SizePass.rankRows,Gram.cols,Counter.env,s.rank] using And.intro s.rank ⟨u,v⟩
  intro j i g _
  let sh := (s.counter Gram.cols (by decide) (by decide) (by decide) (by decide) d j.val).counter
    R (by decide) (by decide) (by decide) (by decide) d i.val
  have ri : (SizePass.rankRows).env (Gram.cols.env h d j.val) d i.val 20=some (i.val : ℤ) := by simp [SizePass.rankRows,Counter.env]
  have cj : (SizePass.rankRows).env (Gram.cols.env h d j.val) d i.val 16=some (j.val : ℤ) := by simp [SizePass.rankRows,Gram.cols,Counter.env]
  have val : g (.inr (.next i j))=some (V i j : ℚ) := by
    rw [show g (.inr (.next i j))=_ from (uPlane m d).off _ _ _ _ (by intros; simp [uPlane])]
    exact data i j
  exact Within.ofStraight ⟨copyPath (sh.vAt ri cj) (sh.uAt ri cj) val⟩ (show SlideStraightCost.price copyUCell=some 16 from rfl)

theorem identityPaid (s : Static p m d h) (a : StateData m d) (fc : Gram.Free Gram.cols h) (fr : Gram.Free R h) :
    Within identity ((L).store h a.grid) ((L).store h {a with u := fun i j => some ((1 : Change d) i j : ℚ)}.grid) (tableFee d d 18) := by
  let f (i j : Fin d) := ((1 : Change d) i j : ℚ)
  rw [← paintU a f]
  apply SlideArrayCost.tabulate (uPlane m d) L h Gram.cols R a.grid f diagCell 18 s.rank fc
  · intro j; obtain ⟨u,v⟩ := fr
    simpa [SizePass.rankRows,Gram.cols,Counter.env,s.rank] using And.intro s.rank ⟨u,v⟩
  intro j i g _
  let sh := (s.counter Gram.cols (by decide) (by decide) (by decide) (by decide) d j.val).counter
    R (by decide) (by decide) (by decide) (by decide) d i.val
  have ri : (SizePass.rankRows).env (Gram.cols.env h d j.val) d i.val 20=some (i.val : ℤ) := by simp [SizePass.rankRows,Counter.env]
  have cj : (SizePass.rankRows).env (Gram.cols.env h d j.val) d i.val 16=some (j.val : ℤ) := by simp [SizePass.rankRows,Gram.cols,Counter.env]
  have loc := sh.uAt (hp := hp) (bg := bg) ri cj
  apply Within.ofStraight _ (show SlideStraightCost.price diagCell=some 18 from rfl)
  apply testLess_run L _ g 20 16 _ _ ri cj
  · intro lt; have ne : i≠j := fun e => by subst i; omega
    simpa [f,Matrix.one_apply,ne,uPlane] using Nonempty.intro (literalPath (a := g) loc 0)
  · intro ge; apply testLess_run L _ g 16 20 _ _ cj ri
    · intro lt; have ne : i≠j := fun e => by subst i; omega
      simpa [f,Matrix.one_apply,ne,uPlane] using Nonempty.intro (literalPath (a := g) loc 0)
    · intro le; have eq : i=j := Fin.ext (by omega)
      simpa [f,Matrix.one_apply,eq,uPlane] using Nonempty.intro (literalPath (a := g) loc 1)

theorem transformPaid (s : Static p m d h) (a : StateData m d) (U V : Change d)
    (uData : ∀ i j, a.u i j=some (U i j : ℚ)) (rData : ∀ i j, a.tables.change j i=some (V i j : ℚ))
    (W : ℕ) (uw : ∀ i j, Rational.Width (U i j:ℚ) W) (rw' : ∀ i j, Rational.Width (V i j:ℚ) W) (fc : Gram.Free Gram.cols h) (fr : Gram.Free SizePass.rankRows h) :
    Within multiply ((L).store h a.grid) ((L).store h {a with v := fun i j => some (combine U V i j : ℚ)}.grid) (tableFee d d (dotFee d W)) := by
  let plane := vPlane m d
  let f (i j : Fin d) := (combine U V i j : ℚ)
  rw [← paintV a f]
  apply SlideArrayCost.tabulate plane L h Gram.cols SizePass.rankRows a.grid f multiplyEntry (dotFee d W) s.rank fc
  · intro j
    obtain ⟨r₁,r₂⟩ := fr
    simpa [SizePass.rankRows,Gram.cols,Counter.env,s.rank] using And.intro s.rank ⟨r₁,r₂⟩
  intro j i g _
  let sh := (s.counter Gram.cols (by decide) (by decide) (by decide) (by decide) d j.val).counter
    SizePass.rankRows (by decide) (by decide) (by decide) (by decide) d i.val
  have ri : SizePass.rankRows.env (Gram.cols.env h d j.val) d i.val 20=some (i.val : ℤ) := by simp [SizePass.rankRows,Counter.env]
  have cj : SizePass.rankRows.env (Gram.cols.env h d j.val) d i.val 16=some (j.val : ℤ) := by
    simp [SizePass.rankRows,Gram.cols,Counter.env]
  have left (k : Fin d) : g (.inr (.current i k))=some (U i k : ℚ) := by
    rw [show g (.inr (.current i k))=_ from plane.off _ _ _ _ (by intros; simp [plane,vPlane])]
    exact uData i k
  have right (k : Fin d) : g (.inl (.inr (.change k j)))=some (V k j : ℚ) := by
    rw [show g (.inl (.inr (.change k j)))=_ from plane.off _ _ _ _ (by intros; simp [plane,vPlane])]
    exact rData k j
  let call := dotBound (l := L) (a := g) 1 sh.rank (sh.uView ri) (sh.rView cj) (sh.vAt ri cj)
    (fun k => (U i k : ℚ)) (fun k => (V k j : ℚ)) left right W (fun k => uw i k) (fun k => rw' k j)
  have val : (fun k => (U i k : ℚ)) ⬝ᵥ (fun k => (V k j : ℚ))=f i j := by
    simp [f,combine,Matrix.mul_apply,dotProduct]
  exact val ▸ call

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
