import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumFace
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumMeter
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumResidual
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumExecute
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLayerParts
import LinftySVP.Layered.Impl.ReduceBasis.MVWalkFace

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
set_option maxRecDepth 12000

theorem walkPrepareU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (z : Coeff d)
    (p s tp vp zp xp n : ℕ) (lay : Walk.Arrangement B V p s tp vp zp xp) :
    Fragment (seqs Walk.beforeFace) (Walk.residualWrites m xp)
      (fun a => Walk.Frame B t V p s tp vp zp xp n a ∧ CoeffAt a zp z)
      (fun b => Face.Input B (t+position B z) V p s xp vp b ∧ CoeffAt b zp z) := by
  apply Path.fragment (fun _ h => Walk.prepare_face h.1 z h.2)
  intro a h
  have hi := lay.above
  have sep := lay.residual
  have bounds : Below B p s tp zp xp := ⟨by omega,fun i j => (lay.basis i j).trans_le (by omega),
    by have := lay.point; omega,sep⟩
  obtain ⟨b,res,ab,pt⟩ := Path.run (residualU B t z p s tp zp xp bounds) a (fun j =>
    let v := (h j).1
    ⟨⟨v.matrix,v.point,(h j).2,v.homeT,v.currentPtr,v.literals⟩,v.outPtr⟩)
  have area : residualRegs ∪ words xp (2*m)⊆Walk.iterationWrites m d zp xp :=
    Finset.union_subset_union (by decide : residualRegs⊆Walk.iterationRegs) Finset.subset_union_right
  have hb j := (h j).1.keep ((ab j).mono area)
  obtain ⟨c,move,bc,ptr⟩ := Path.run (moveU target MV.residual xp) b
    (fun j => ⟨(hb j).outPtr,(hb j).literals.1⟩)
  have hc j := (hb j).keep ((bc j).mono ((show {target.val}⊆Walk.iterationRegs by decide).trans Finset.subset_union_left))
  let x := t+position B z
  let P (u : Memory) := Literals u ∧ u rows.val=(m : ℤ) ∧ u target.val=(xp : ℤ) ∧ PointAt u xp x
  obtain ⟨e,measure,_,_⟩ := Path.run (UniformPreparedLayerParts.pointWidthU x target wt xp (by decide) (by decide)
    (by decide) (by decide) P (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2.1) (fun _ h => h.2.2.2)) c
    (fun j => ⟨(hc j).literals,(hc j).matrix.height,ptr j,(pt j).keep (by decide : 166≤257) ((bc j).mono (by decide))⟩)
  exact ⟨_,res.seq (move.seq (measure.seq (Path.skip _)))⟩

theorem walkFaceU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (z : Coeff d)
    (p s tp vp zp xp n ops pk : ℕ) (lay : Walk.Arrangement B V p s tp vp zp xp) :
    let x := t+position B z
    let r := C5.face B x V
    Fragment (seqs Walk.faceParts) (Walk.faceWrites m xp)
      (fun a => Walk.Frame B t V p s tp vp zp xp n a ∧ CoeffAt a zp z ∧ MV.Ledger a ops pk)
      (fun e => Face.Input B x V p s xp vp e ∧ CoeffAt e zp z ∧ Face.Selected r.out e ∧ Face.Borrow vp d V.length e ∧
        MV.Ledger e (ops+r.localOps) (max pk r.peak)) := by
  intro x r
  apply Path.fragment (fun _ h => Walk.face_path h.1 z h.2.1 ops pk h.2.2)
  intro a h
  obtain ⟨b,prep,ab,v⟩ := Path.run (walkPrepareU B t V z p s tp vp zp xp n lay) a (fun j => ⟨(h j).1,(h j).2.1⟩)
  have hi := lay.above
  have sep := lay.residual
  have cash j := (h j).2.2.keep (ab j)
    (by simp [Walk.residualWrites,residualRegs,locals,words,ledger,show ctl=256 from rfl]; omega)
    (by simp [Walk.residualWrites,residualRegs,locals,words,peak,show ctl=256 from rfl]; omega)
  obtain ⟨e,face,_,_⟩ := Path.run (faceU B x V p s xp vp ops pk) b (fun j => ⟨(v j).1,cash j⟩)
  exact ⟨_,Path.append (xs := Walk.beforeFace) (ys := [Face.body]) prep (face.seq (Path.skip _))⟩

structure WalkBill {m d} (B : Mat m d) (t x : Point m) (V : List (Coeff d)) (z : Coeff d) (best : ℚ × Coeff d)
    (p s tp vp zp xp n ops pk : ℕ) (a : Memory) : Prop where
  frame : Walk.Frame B t V p s tp vp zp xp n a
  selected : Face.Selected best a
  borrow : Face.Borrow vp d V.length a
  current : CoeffAt a zp z
  width : a wt.val=(pwidth x : ℤ)
  bill : MV.Ledger a ops pk

theorem walkBillU {m d} (B : Mat m d) (t x : Point m) (V : List (Coeff d)) (z : Coeff d) (best : ℚ × Coeff d)
    (p s tp vp zp xp n ops pk : ℕ) :
    Fragment (seqs Walk.billParts) Walk.chargeWrites (WalkBill B t x V z best p s tp vp zp xp n ops pk)
      (fun b => Rational.Pair b 142 (n : ℚ) ∧ MV.Ledger b (ops+arithmeticFee (Walk.arg B x n z best.2))
        (max pk (Walk.arg B x n z best.2))) := by
  let P := WalkBill B t x V z best p s tp vp zp xp n ops pk
  let At (sp : ℕ) (a : Memory) := P a ∧ a Face.winner.val=(sp : ℤ) ∧ CoeffAt a sp best.2
  have atPtr (sp : ℕ) : Runs (seqs Walk.billParts) (At sp) := by
    apply Runs.family
    intro a h
    have fr j := (h j).1.frame
    obtain ⟨b,m1,ab,xw⟩ := Path.run (coeffMeterU .left current (by decide) (by decide) zp z) a
      (fun j => ⟨(fr j).literals,(fr j).matrix.columns,(fr j).currentPtr,(h j).1.current⟩)
    have abLow j := (ab j).mono (by decide : _⊆locals 141)
    obtain ⟨c,m2,bc,yw⟩ := Path.run (coeffMeterU .right Face.winner (by decide) (by decide) sp best.2) b
      (fun j => ⟨local_literals (abLow j) (fr j).literals,(ab j _ (by decide)).trans (fr j).matrix.columns,
        (ab j _ (by decide)).trans (h j).2.1,(h j).2.2.keep (by decide) (abLow j)⟩)
    let F := locals 67 ∪ {140,141}
    have ac j : SameOutside F (a j) (c j) := ((ab j).mono (by decide : _⊆F)).trans ((bc j).mono (by decide))
    obtain ⟨e,bits,ce,len⟩ := Path.run (SlideMemory.uniformPaid (SlideMeasure.bitMeter Walk.scale 142 (n : ℤ))) c
      (fun j => ⟨local_literals ((ac j).mono (by decide : F⊆locals 142)) (fr j).literals,
        (ac j _ (by decide)).trans (fr j).scaleVal⟩)
    let G := locals 67 ∪ {140,141,142}
    have ae j : SameOutside G (a j) (e j) := ((ac j).mono (by decide : F⊆G)).trans ((ce j).mono (by decide))
    let tail := seqs [block [.add widthArg wb wt,.add widthArg widthArg 140,.add widthArg widthArg 141,
      .add widthArg widthArg 142],charge,block [mov 142 Walk.scale,.const 143 1]]
    obtain ⟨u,finish⟩ := scalarPath tail [(152,width B),(153,pwidth x),(140,zwidth z),(141,zwidth best.2),
        (142,n.size),(44,0),(46,2),(216,ops),(217,pk),(174,n)] e
      (by change (Scalar.check _ ([152,153,140,141,142,44,46,216,217,174] : List ℕ).toFinset).isSome=true; decide +kernel)
      (fun j => ⟨(ae j 152 (by decide)).trans (fr j).widthB,(ae j 153 (by decide)).trans (h j).1.width,
        (ce j 140 (by decide)).trans ((bc j 140 (by decide)).trans (xw j)),(ce j 141 (by decide)).trans (yw j),
        len j,(ae j 44 (by decide)).trans (fr j).literals.1,(ae j 46 (by decide)).trans (fr j).literals.2.2,
        (ae j 216 (by decide)).trans (h j).1.bill.1,(ae j 217 (by decide)).trans (h j).1.bill.2,
        (ae j 174 (by decide)).trans (fr j).scaleVal,trivial⟩)
    exact ⟨_,m1.seq (m2.seq (bits.seq finish))⟩
  have union := Runs.bounded (P := At) (vp+V.length*d+1) (fun sp _ => atPtr sp)
  have all : Runs (seqs Walk.billParts) P := by
    apply union.weaken
    intro a h
    obtain ⟨sp,lo,ptr,vec⟩ := borrowed h.selected h.borrow
    exact ⟨sp,lo,h,ptr,vec⟩
  apply all.withSpec
  intro a h
  exact Walk.bill_path h.frame x z best h.selected h.current h.width ops pk h.bill

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
