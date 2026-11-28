import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumWalkFace
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumCompare
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumVectors
import LinftySVP.Layered.Impl.ReduceBasis.MVWalkIteration

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
set_option maxRecDepth 12000

structure WalkLive {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp xp n : ℕ)
    (z : Coeff d) (fuel ops pk : ℕ) (a : Memory) : Prop where
  frame : Walk.Frame B t V p s tp vp zp xp n a
  vector : CoeffAt a zp z
  left : a Walk.remaining.val=(fuel : ℤ)
  bill : MV.Ledger a ops pk

structure WalkChoice {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp xp n : ℕ)
    (z : Coeff d) (best : ℚ × Coeff d) (fuel ops pk : ℕ) (a : Memory) : Prop extends
    WalkLive B t V p s tp vp zp xp n z fuel ops pk a where
  selected : Face.Selected best a
  borrow : Face.Borrow vp d V.length a
  scalePair : Rational.Pair a 142 (n : ℚ)

theorem againRuns {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp xp n : ℕ)
    (z : Coeff d) (best : ℚ × Coeff d) (k ops pk : ℕ) (lay : Walk.Arrangement B V p s tp vp zp xp) :
    Runs Walk.again (WalkChoice B t V p s tp vp zp xp n z best (k+1) ops pk) := by
  let P := WalkChoice B t V p s tp vp zp xp n z best (k+1) ops pk
  let At (sp : ℕ) (a : Memory) := P a ∧ a Face.winner.val=(sp : ℤ) ∧ CoeffAt a sp best.2
  have each (sp : ℕ) : Runs Walk.again (At sp) := by
    by_cases safe : ReadableDuring sp zp d
    swap; · exact ⟨⟨0,0,0⟩,fun _ _ _ h => (safe (h.1.borrow.safe h.2.1 lay.facets)).elim⟩
    apply Runs.family
    intro a h
    obtain ⟨b,sub,ab,_⟩ := Path.run (subScaledU current Face.winner Walk.scale zp sp z best.2 n lay.above
      (by decide) (by decide) (by decide) safe) a (fun j =>
      let f := (h j).1.frame
      ⟨f.currentPtr,f.currentPtr,(h j).2.1,f.scaleVal,f.matrix.columns,f.literals,(h j).1.vector,(h j).2.2⟩)
    have reg j (r : R) (hr : 120≤r.val) := outside_cursor lay.above (ab j) r hr
    let tail := seqs [op (dec Walk.remaining),.ifPos Walk.remaining .skip (op (inc ledger))]
    obtain ⟨c,close⟩ := scalarPath tail [(177,((k+1 : ℕ) : ℤ)),(45,1),(216,ops)] b (by rfl)
      (fun j => ⟨(reg j Walk.remaining (by decide)).trans (h j).1.left,
        (vector_literals lay.above (ab j) (h j).1.frame.literals).2.1,
        (reg j ledger (by decide)).trans (h j).1.bill.1,trivial⟩)
    exact ⟨_,sub.seq close⟩
  apply (Runs.bounded (P := At) (vp+V.length*d+1) (fun sp _ => each sp)).weaken
  intro a h
  obtain ⟨sp,bd,addr,vec⟩ := borrowed h.selected h.borrow
  exact ⟨sp,bd,h,addr,vec⟩

theorem walkIterationU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp xp n : ℕ)
    (z : Coeff d) (k ops pk : ℕ) (lay : Walk.Arrangement B V p s tp vp zp xp) :
    let r := Walk.choice B t V z
    let active := (n : ℚ)<r.out.1
    Fragment Walk.iteration (Walk.iterationWrites m d zp xp)
      (WalkLive B t V p s tp vp zp xp n z (k+1) ops pk)
      (WalkLive B t V p s tp vp zp xp n (if active then Walk.moved n z r.out.2 else z)
        (if active then k else 0) (ops+Walk.fee B t V n z+(if active then Walk.lastFee k else 0))
        (max pk (Walk.peakAt B t V n z))) := by
  intro r active
  let D := Walk.iterationWrites m d zp xp
  apply Path.fragment
  · intro a h
    obtain ⟨u,run,fr,rem,vec,bill⟩ := Walk.iteration_path h.frame z h.vector k ops pk h.left h.bill
    exact ⟨_,run,fr,h.frame.keep fr,vec,rem,bill⟩
  intro a h
  let x := t+position B z
  obtain ⟨b,f,ab,face⟩ := Path.run (walkFaceU B t V z p s tp vp zp xp n ops pk lay) a
    (fun j => ⟨(h j).frame,(h j).vector,(h j).bill⟩)
  have area : Walk.faceWrites m xp⊆D := Finset.union_subset_union (by decide) Finset.subset_union_right
  have hb j := (h j).frame.keep ((ab j).mono area)
  obtain ⟨c,w,bc,bill⟩ := Path.run (walkBillU B t x V z r.out p s tp vp zp xp n (ops+r.localOps) (max pk r.peak)) b
    (fun j => ⟨hb j,(face j).2.2.1,(face j).2.2.2.1,(face j).2.1,(face j).1.pointWidth,(face j).2.2.2.2⟩)
  let push {S : Finset ℕ} (inc : S⊆Walk.iterationRegs) : S⊆D := inc.trans Finset.subset_union_left
  let P := WalkChoice B t V p s tp vp zp xp n z r.out (k+1)
    ((ops+r.localOps)+arithmeticFee (Walk.arg B x n z r.out.2)) (max (max pk r.peak) (Walk.arg B x n z r.out.2))
  have hi := lay.above
  have sep := lay.residual
  have pc j : P (c j) :=
    ⟨⟨(hb j).keep ((bc j).mono (push (by decide))),((face j).2.1).keep (by decide : 256≤257) ((bc j).mono (by decide)),
      (bc j _ (by decide)).trans ((ab j _ (by simp [Walk.faceWrites,residualRegs,Face.writes,billWrites,locals,
        words,Walk.remaining,show ctl=256 from rfl]; omega)).trans (h j).left),(bill j).2⟩,
      (face j).2.2.1.keep (bc j) (by decide) (by decide) (by decide) (by decide),
      (face j).2.2.2.1.keep (bc j) (by decide),(bill j).1⟩
  have stable (a b : Memory) (h : P a) (fr : SameOutside {47,48,49} a b) : P b :=
    ⟨⟨h.frame.keep (fr.mono (push (by decide))),h.vector.bank fr (by decide),(fr _ (by decide)).trans h.left,
      h.bill.keep fr (by decide) (by decide)⟩,h.selected.keep fr (by decide) (by decide) (by decide) (by decide),
      h.borrow.keep fr (by decide),keepPair fr (by decide) (by decide) h.scalePair⟩
  have tail : Runs Walk.testCode P := Runs.qlt 142 Face.ratio (n : ℚ) r.out.1 (by decide) (by decide)
    (by decide) (by decide) (fun _ h => h.scalePair) (fun _ h => h.selected.ratioVal) stable
    (fun _ => againRuns B t V p s tp vp zp xp n z r.out k _ _ lay) (fun _ => constRuns _ _ P)
  obtain ⟨e,go⟩ := tail.use c pc
  exact ⟨_,Path.append (xs := Walk.faceParts++Walk.billParts) (ys := [Walk.testCode])
    (Path.append (xs := Walk.faceParts) (ys := Walk.billParts) f w) (go.seq (Path.skip _))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
