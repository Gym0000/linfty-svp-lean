import LinftySVP.Layered.Impl.ReduceBasis.SizeRows

/-! The triangular correction for one intrinsic dual column. The working
vector is stored in Gram's residual plane. Division by zero follows Rat.div. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDual
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26
open private C5.ArithmeticProof.dualStep from LinftySVP.Layered.Proofs.C5.Arithmetic

def dualPrefix {m d} (B : Mat m d) (i : Fin d) (n : ℕ) : Point m :=
  ((List.finRange d).take n).foldl (C5.ArithmeticProof.dualStep B i) 0

@[simp] theorem prefix_zero {m d} (B : Mat m d) (i : Fin d) : dualPrefix B i 0 = 0 := by
  simp [dualPrefix]

theorem prefix_step {m d} (B : Mat m d) (i j : Fin d) (r : Fin m) :
    dualPrefix B i (j.val+1) r = dualPrefix B i j.val r -
      ((dualPrefix B i j.val ⬝ᵥ col B j - (if i=j then 1 else 0)) / gsSq B j) * rationalGS B j r := by
  unfold dualPrefix
  rw [List.take_succ_eq_append_getElem (show j.val < (List.finRange d).length by simp)]
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
  rw [show (List.finRange d)[j.val]'(by simp) = j by apply Fin.ext; simp]
  simp only [
    C5.ArithmeticProof.dualStep,Gram.norm_dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem prefix_full {m d} (B : Mat m d) (i : Fin d) : dualPrefix B i d = col (dual B) i := by
  rw [dualPrefix,List.take_of_length_le (by simp)]
  funext r
  simp only [dual,tabulate_eq,col,Fin.getElem_fin,Vector.getElem_ofFn]
  rfl

def zeroVector := Gram.rows.code (literal 0 (Gram.elem Gram.resCol 20))
def diag := testLess 16 18 (literal 0 Gram.productCell)
  (testLess 18 16 (literal 0 Gram.productCell) (literal 1 Gram.productCell))
def delta := dot 0 Gram.resCol (Gram.basisCol 18) Gram.ratioCell
def subtract := binary .sub Gram.ratioCell Gram.productCell Gram.ratioCell
def divide := binary .div Gram.ratioCell (Gram.sqCell 18) Gram.ratioCell
def correct : Text := .seq delta (.seq diag (.seq subtract (.seq divide (Gram.axpy .star 18))))
def allCols : Counter := ⟨1,18,19,by decide,by decide,by decide⟩
def column : Text := .seq zeroVector (allCols.code correct)

variable {p m d : ℕ} {hp : 257 < p} {bg : Store} {h : Headers}
local notation "L" => Gram.layout p m d hp bg

theorem zeroPath (s : Gram.Static p m d h) (a : Gram.Data m d) (free : Gram.Free Gram.rows h) :
    Gram.DataRow L h zeroVector a {a with residual := fun _ => some 0} := by
  let state (k : ℕ) := {a with residual := Gram.partialVec a.residual (fun _ => 0) k}
  have loop := Gram.rows.run L h (fun k => (state k).grid) m (literal 0 (Gram.elem Gram.resCol 20))
    s.n free.1 free.2
  apply (by simpa [state,zeroVector,Gram.DataRow] using loop : _ → _)
  intro r
  have st := s.counter Gram.rows (by decide) (by decide) m r.val
  let f := literalPath (l := L) (a := (state r.val).grid) (st.resAt (Gram.row_index h m r)) 0
  simpa [Gram.updateRes,state,Gram.partial_step] using Nonempty.intro f

theorem diagPath (s : Gram.Static p m d h) (a : Gram.Data m d) (i j : Fin d)
    (colI : h 16=some (i.val : ℤ)) (colJ : h 18=some (j.val : ℤ)) :
    Gram.DataRow L h diag a {a with product := some (if i=j then 1 else 0)} := by
  apply testLess_run L h a.grid 16 18 _ _ colI colJ
  · intro lt
    have ne : i≠j := by rintro rfl; omega
    simpa [Gram.updateProduct,ne] using Nonempty.intro (literalPath (a := a.grid) (s.productAt (hp := hp) (bg := bg)) 0)
  · intro ge
    apply testLess_run L h a.grid 18 16 _ _ colJ colI
    · intro lt
      have ne : i≠j := by rintro rfl; omega
      simpa [Gram.updateProduct,ne] using Nonempty.intro (literalPath (a := a.grid) (s.productAt (hp := hp) (bg := bg)) 0)
    · intro le
      have eq : i=j := Fin.ext (by omega)
      simpa [Gram.updateProduct,eq] using Nonempty.intro (literalPath (a := a.grid) (s.productAt (hp := hp) (bg := bg)) 1)

def workVec {m d} (B : Mat m d) (v : Point m) : Gram.Data m d :=
  {Gram.stage B d with residual := fun r => some (v r)}

theorem correctPath (s : Gram.Static p m d h) (B : Mat m d) (i j : Fin d)
    (colI : h 16=some (i.val : ℤ)) (colJ : h 18=some (j.val : ℤ)) (free : Gram.Free Gram.rows h) :
    Gram.DataRow L h correct (workVec B (dualPrefix B i j.val)) (workVec B (dualPrefix B i (j.val+1))) := by
  let v := dualPrefix B i j.val
  let a := workVec B v
  let x := v ⬝ᵥ col B j
  let z : ℚ := if i=j then 1 else 0
  let t := (x-z)/gsSq B j
  let a₁ := {a with ratio := some x}
  let a₂ := {a₁ with product := some z}
  let a₃ := {a₂ with ratio := some (x-z)}
  let a₄ := {a with ratio := some t}
  let f := dotPath (l := L) (a := a.grid) 0 s.n s.resView (s.basisView colJ) s.ratioAt
    v (col B j) (fun _ => rfl) (fun _ => rfl)
  have dotp : Row L h delta a.grid a₁.grid := by simpa only [delta,a₁,x,Gram.updateRatio] using f
  obtain ⟨diagp⟩ := diagPath (hp := hp) (bg := bg) s a₁ i j colI colJ
  let sub := binaryPath (l := L) (a := a₂.grid) .sub s.ratioAt s.productAt s.ratioAt
    (show a₂.ratio=some x from rfl) (show a₂.product=some z from rfl)
  have subp : Row L h subtract a₂.grid a₃.grid := by simpa only [subtract,a₃,Gram.updateRatio,Rational.Kind.value] using sub
  have sq : a₃.square j=some (gsSq B j) := by simp [a₃,a₂,a₁,a,workVec,Gram.stage,j.isLt]
  let div := binaryPath (l := L) (a := a₃.grid) .div s.ratioAt (s.sqAt colJ) s.ratioAt
    (show a₃.ratio=some (x-z) from rfl) sq
  have divp : Row L h divide a₃.grid a₄.grid := by
    apply div.weaken
    rw [Gram.updateRatio]
    apply Gram.grid_le
    intro k q hit
    cases k <;> first | exact hit | simp [a₄,a,workVec,Gram.stage,Gram.Data.grid] at hit
  obtain ⟨ax⟩ := Gram.axpy_run (hp := hp) (bg := bg) s a₄ .star j 18 (by decide) colJ free v
    (rationalGS B j) t (fun _ => rfl)
    (by intro r; simp [a₄,a,workVec,Gram.stage,Gram.Data.grid,Gram.Source.key,j.isLt]) rfl rfl
  refine ⟨(dotp.seq (diagp.seq (subp.seq (divp.seq ax)))).weaken ?_⟩
  apply Gram.grid_le
  intro k q hit
  cases k with
  | residual r => simpa only [Gram.Data.grid,workVec,prefix_step,v,t,x,z] using hit
  | ratio => contradiction
  | _ => exact hit

theorem columnPath (s : Gram.Static p m d h) (B : Mat m d) (i : Fin d)
    (colI : h 16=some (i.val : ℤ)) (fc : Gram.Free allCols h) (fr : Gram.Free Gram.rows h) :
    Gram.DataRow L h column (Gram.stage B d) (workVec B (col (dual B) i)) := by
  obtain ⟨zero⟩ := zeroPath (hp := hp) (bg := bg) s (Gram.stage B d) fr
  have loop := allCols.run L h (fun k => (workVec B (dualPrefix B i k)).grid) d correct s.rank fc.1 fc.2
  have go := loop fun j => correctPath (hp := hp) (bg := bg)
    (s.counter allCols (by decide) (by decide) d j.val) B i j
    (by simp [allCols,Counter.env,colI]) (by simp [allCols,Counter.env])
    (by simpa [allCols,Gram.Free,Gram.rows,Counter.env] using fr)
  rw [prefix_full,prefix_zero] at go
  exact ⟨zero.seq (Classical.choice go)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDual
