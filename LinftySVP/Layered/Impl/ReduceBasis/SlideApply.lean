import LinftySVP.Layered.Impl.ReduceBasis.LLLEntry

/-! Dense rectangular B times a transposed-storage integer change U. Both
inputs stay live while the disjoint result plane is being filled. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideApply
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def outputPlane (m d : ℕ) : Plane (LLL.Key m d) m d where
  key r j := .inl (.inr (.output r j))
  inj := by intro _ _ _ _ eq; simpa using eq

theorem paint {m d} (a : LLL.StateData m d) (A : Mat m d) :
    (outputPlane m d).paint a.grid (fun i j => A i j) (d*m) =
      {a with tables := {a.tables with output := fun j r => some (A r j)}}.grid := by
  funext k
  rcases k with (k|k)|k
  · rw [Plane.off]; rfl; intros; simp [outputPlane]
  · cases k with
    | output r j => exact ((outputPlane m d).atKey a.grid (fun i j => A i j) (d*m) r j).trans (ite_eq_left (ordinal_lt ..))
    | _ => rw [Plane.off]; rfl; intros; simp [outputPlane]
  · rw [Plane.off]; rfl; intros; simp [outputPlane]

def offsets : List Arith := [.mul 30 20 1,.mul 31 16 1]
def bRow : Column := ⟨4,10,30⟩
def uColumn : Column := ⟨34,10,31⟩
def scalar := dot 1 bRow uColumn (SizePass.outputCell 20 16)
def cell : Text := .seq (ArrayKernel.arithmetic offsets) scalar
def code := Gram.cols.code (Gram.rows.code cell)

variable {p m d : ℕ} {hp : 257<p} {bg : Store} {h : Headers}
local notation "L" => LLL.layout p m d hp bg

/-- Descriptor setup shared by the plain and the priced cell: the two operand columns and
both loop indices after the offset arithmetic. -/
theorem cellColumns (s : LLL.Static p m d h) (r : Fin m) (j : Fin d)
    (row : h 20=some (r.val : ℤ)) (colJ : h 16=some (j.val : ℤ)) :
    LLL.Static p m d (result offsets h) ∧
      AtColumn L (result offsets h) bRow ⟨p+2*(r.val*d),2⟩ (fun k : Fin d => .inl (.inl (.basis r k))) ∧
      AtColumn L (result offsets h) uColumn ⟨LLL.uBase p m d+2*(j.val*d),2⟩ (fun k : Fin d => .inr (.current k j)) ∧
      result offsets h 20=some (r.val : ℤ) ∧ result offsets h 16=some (j.val : ℤ) := by
  let hh := result offsets h
  have eq30 : hh 30=some ((r.val*d : ℕ) : ℤ) := by simp [hh,offsets,result,Arith.update,Arith.val,Arith.dst,row,s.rank]
  have eq31 : hh 31=some ((j.val*d : ℕ) : ℤ) := by simp [hh,offsets,result,Arith.update,Arith.val,Arith.dst,colJ,s.rank]
  have same : LLL.Agrees h hh := by
    intro b hb
    have n : b≠30 := by rintro rfl; rcases hb with h|h|h <;> contradiction
    have n' : b≠31 := by rintro rfl; rcases hb with h|h|h <;> contradiction
    simp [hh,offsets,result,Arith.update,Arith.dst,n,n']
  have st := s.move same
  have lcol : AtColumn L hh bRow ⟨p+2*(r.val*d),2⟩
      (fun k : Fin d => .inl (.inl (.basis r k))) := by
    refine ⟨by simp [bRow,st.basis],st.two,by simp [bRow,eq30],?_,by dsimp; omega,?_⟩
    · simp [bRow,st.basis,eq30]
    · intro k; simp [LLL.layout,SizePass.layout,Layout.banks,Gram.layout,Gram.offset,DotProduct.View.atIndex]; ring
  have rcol : AtColumn L hh uColumn ⟨LLL.uBase p m d+2*(j.val*d),2⟩
      (fun k : Fin d => .inr (.current k j)) := by
    refine ⟨by simp [uColumn,st.u],st.two,by simp [uColumn,eq31],?_,?_,?_⟩
    · simp [uColumn,st.u,eq31]
    · dsimp [LLL.uBase,SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC,
        Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
    · intro k; simp [LLL.layout,Layout.banks,LLL.auxLayout,LLL.auxIndex,DotProduct.View.atIndex]; ring
  exact ⟨st,lcol,rcol,by simp [offsets,result,Arith.update,Arith.dst,row],by simp [offsets,result,Arith.update,Arith.dst,colJ]⟩

theorem cellHeaders (fresh : h 30=none ∧ h 31=none) (b : Port) (z : ℤ) (hx : h b=some z) : result offsets h b=some z := by
  have n : b≠30 := by rintro rfl; rw [fresh.1] at hx; contradiction
  have n' : b≠31 := by rintro rfl; rw [fresh.2] at hx; contradiction
  simpa [offsets,result,Arith.update,Arith.dst,n,n'] using hx

theorem cellPath (s : LLL.Static p m d h) (g : Grid (LLL.Key m d)) (B : Mat m d) (U : Change d)
    (r : Fin m) (j : Fin d) (row : h 20=some (r.val : ℤ)) (colJ : h 16=some (j.val : ℤ))
    (fresh : h 30=none ∧ h 31=none)
    (left : ∀ k, g (.inl (.inl (.basis r k)))=some (B r k))
    (right : ∀ k, g (.inr (.current k j))=some (U k j : ℚ)) :
    Nonempty (Row L h cell g (Function.update g (.inl (.inr (.output r j))) (some (applyChange B U r j)))) := by
  obtain ⟨st,lcol,rcol,ri,cj⟩ := cellColumns (hp := hp) (bg := bg) s r j row colJ
  let dest := (st.toSize.outputAt (hp := hp) (bg := fun _ => none) ri cj).left
    (LLL.auxLayout p m d hp bg) (LLL.separated hp bg)
  let call := dotPath (a := g) 1 st.rank lcol rcol dest (B r) (fun k => (U k j : ℚ)) left right
  obtain ⟨prep⟩ := arithPath L g offsets h (by simp [offsets,defined,Arith.ready,Arith.dst,Arith.update,row,colJ,s.rank])
  exact ⟨(prep.seq call).weaken (headers_inc _ _ (cellHeaders fresh))⟩

theorem path (s : LLL.Static p m d h) (a : LLL.StateData m d) (U : Change d)
    (data : ∀ i j, a.u i j=some (U i j : ℚ)) (fc : Gram.Free Gram.cols h)
    (fr : Gram.Free Gram.rows h) (fresh : h 30=none ∧ h 31=none) :
    let A := applyChange a.gram.basis U
    Nonempty (Row L h code a.grid {a with tables := {a.tables with output := fun j r => some (A r j)}}.grid) := by
  intro A
  rw [← paint]
  let plane := outputPlane m d
  apply plane.tabulate L h Gram.cols Gram.rows a.grid A cell s.rank fc
  · intro j; obtain ⟨f,g⟩ := fr
    simpa [Gram.rows,Gram.cols,Counter.env,s.n] using And.intro s.n ⟨f,g⟩
  intro j r g
  have st := (s.counter Gram.cols (by decide) (by decide) (by decide) (by decide) d j.val).counter
    Gram.rows (by decide) (by decide) (by decide) (by decide) m r.val
  apply cellPath st g a.gram.basis U r j (Gram.row_index _ _ _) (by simp [Gram.cols,Gram.rows,Counter.env])
    (by simpa [Gram.cols,Gram.rows,Counter.env] using fresh)
  · intro k
    rw [show g (.inl (.inl (.basis r k)))=_ from plane.off _ _ _ _ (by intros; simp [plane,outputPlane])]
    rfl
  · intro k
    rw [show g (.inr (.current k j))=_ from plane.off _ _ _ _ (by intros; simp [plane,outputPlane])]
    exact data k j

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideApply
