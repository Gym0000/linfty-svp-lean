import LinftySVP.Layered.Impl.ReduceBasis.SlideDotCharge

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideApply
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 SlideSteps SlideArrayCost

def productFee (m d W : ℕ) := 5+(5+(2+dotFee d W+6)*m+6)*d

variable {p m d : ℕ} {hp : 257<p} {bg : Store} {h : Headers}
local notation "L" => LLL.layout p m d hp bg

private theorem cellPaid (s : LLL.Static p m d h) (g : Grid (LLL.Key m d)) (B : Mat m d) (U : Change d)
    (r : Fin m) (j : Fin d) (row : h 20=some (r.val : ℤ)) (colJ : h 16=some (j.val : ℤ))
    (fresh : h 30=none ∧ h 31=none)
    (left : ∀ k, g (.inl (.inl (.basis r k)))=some (B r k))
    (right : ∀ k, g (.inr (.current k j))=some (U k j : ℚ)) :
    Within cell ((LLL.layout p m d hp bg).store h g) ((LLL.layout p m d hp bg).store h (Function.update g (.inl (.inr (.output r j))) (some (applyChange B U r j))))
      (2+dotFee d (width B+width (intMatrixRat U))) := by
  obtain ⟨st,lcol,rcol,ri,cj⟩ := cellColumns (hp := hp) (bg := bg) s r j row colJ
  let dest := (st.toSize.outputAt (hp := hp) (bg := fun _ => none) ri cj).left
    (LLL.auxLayout p m d hp bg) (LLL.separated hp bg)
  let call := dotBound (a := g) 1 st.rank lcol rcol dest (B r) (fun k => (U k j : ℚ)) left right
    (width B+width (intMatrixRat U)) (fun i => widthAt B r i (Nat.le_add_right ..))
    (fun i => widthAt (intMatrixRat U) i j (Nat.le_add_left ..))
  have prep := Within.ofStraight (arithPath L g offsets h (by simp [offsets,defined,Arith.ready,Arith.dst,Arith.update,row,colJ,s.rank]))
    (show SlideStraightCost.price (ArrayKernel.arithmetic offsets)=some 2 from rfl)
  exact (prep.seq call).weaken (headers_inc _ _ (cellHeaders fresh))

theorem product (s : LLL.Static p m d h) (a : LLL.StateData m d) (U : Change d)
    (data : ∀ i j, a.u i j=some (U i j : ℚ)) (fc : Gram.Free Gram.cols h)
    (fr : Gram.Free Gram.rows h) (fresh : h 30=none ∧ h 31=none) :
    let A := applyChange a.gram.basis U
    Within code ((LLL.layout p m d hp bg).store h a.grid) ((LLL.layout p m d hp bg).store h {a with tables := {a.tables with output := fun j r => some (A r j)}}.grid)
      (productFee m d (width a.gram.basis+width (intMatrixRat U))) := by
  intro A
  rw [← paint]
  let plane := outputPlane m d
  apply tabulate plane L h Gram.cols Gram.rows a.grid A cell _ s.rank fc
  · intro j; obtain ⟨f,g⟩ := fr
    simpa [Gram.rows,Gram.cols,Counter.env,s.n] using And.intro s.n ⟨f,g⟩
  intro j r g
  have st := (s.counter Gram.cols (by decide) (by decide) (by decide) (by decide) d j.val).counter
    Gram.rows (by decide) (by decide) (by decide) (by decide) m r.val
  apply cellPaid st g a.gram.basis U r j (Gram.row_index _ _ _) (by simp [Gram.cols,Gram.rows,Counter.env])
    (by simpa [Gram.cols,Gram.rows,Counter.env] using fresh)
  · intro k
    rw [show g (.inl (.inl (.basis r k)))=_ from plane.off _ _ _ _ (by intros; simp [plane,outputPlane])]
    rfl
  · intro k
    rw [show g (.inr (.current k j))=_ from plane.off _ _ _ _ (by intros; simp [plane,outputPlane])]
    exact data k j

/-- Charged rectangular multiplication on the actual descriptor bank. Its count
depends only on the dimensions and the widths of the two real operand planes. -/
theorem densePaid {p m d} (hp : 257<p) (B : Mat m d) (U : Change d) :
    Paid code (LLL.owned p m d)
      (fun u => SlideDescriptors.Described p m d u ∧ SlideInstall.Data (SlideWire.word B) p u ∧
        SlideInstall.Data (SlideWire.word (SlideWire.changeGrid U)) (LLL.uBase p m d) u)
      (SlideInstall.Data (SlideWire.word (C5.applyChange B U)) (SizePass.baseR p m d))
      (productFee m d (width B+width (intMatrixRat U))) := by
  exact (product (hp := hp) (bg := fun _ => none) (LLL.Shape.initial p m d).static (LLL.initialData B U) U
    (fun _ _ => rfl) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩).paid (dense hp B U) (denseSource hp B U)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideApply
