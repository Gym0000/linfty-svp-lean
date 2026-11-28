import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumWalkStep
import LinftySVP.Layered.Impl.ReduceBasis.MVCVPSweep

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
set_option maxRecDepth 12000

structure WalkCursor (d : ℕ) where
  left : ℕ
  z : Coeff d
  ops : ℕ
  pk : ℕ

def walkNext {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (n : ℕ) (s : WalkCursor d) : WalkCursor d :=
  let r := Walk.choice B t V s.z
  let on := (n : ℚ)<r.out.1
  ⟨if on then s.left-1 else 0,if on then Walk.moved n s.z r.out.2 else s.z,
   s.ops+Walk.fee B t V n s.z+(if on then Walk.lastFee (s.left-1) else 0),max s.pk (Walk.peakAt B t V n s.z)⟩

theorem WalkLive.reset {m d B t V p s tp vp zp xp n z fuel ops pk a}
    (h : @WalkLive m d B t V p s tp vp zp xp n z fuel ops pk a) :
    WalkLive B t V p s tp vp zp xp n z fuel ops pk (a.update ctl 1) := by
  have f := SameOutside.update_singleton a ctl (1 : ℤ)
  have ctlD : ctl ∈ Walk.iterationWrites m d zp xp :=
    Finset.mem_union_left _ (by decide : ctl ∈ Walk.iterationRegs)
  exact ⟨h.frame.keep (f.mono (Finset.singleton_subset_iff.mpr ctlD)), h.vector.bank f (by decide),
    (f _ (by decide)).trans h.left, h.bill.keep f (by decide) (by decide)⟩

theorem walkLoopU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp xp n : ℕ)
    (z : Coeff d) (fuel ops pk : ℕ) (lay : Walk.Arrangement B V p s tp vp zp xp) :
    Fragment (.whilePos Walk.remaining Walk.iteration) (Walk.iterationWrites m d zp xp)
      (WalkLive B t V p s tp vp zp xp n z fuel ops pk) (Walk.Frame B t V p s tp vp zp xp n) := by
  let D := Walk.iterationWrites m d zp xp
  let P (c : WalkCursor d) := WalkLive B t V p s tp vp zp xp n c.z c.left c.ops c.pk
  have ctlD : ctl∈D := Finset.mem_union_left _ (by decide : ctl∈Walk.iterationRegs)
  have dec (c : WalkCursor d) (on : 0<c.left) : (walkNext B t V n c).left<c.left := by
    simp only [walkNext]; split <;> omega
  have step (c : WalkCursor d) (on : 0<c.left) : Fragment Walk.iteration D (P c) (P (walkNext B t V n c)) := by
    obtain ⟨left,z,ops,pk⟩ := c
    cases left with
    | zero => exact (Nat.not_lt_zero _ on).elim
    | succ k => simpa only [P,walkNext,Nat.add_one_sub_one,Nat.succ_eq_add_one] using
        walkIterationU B t V p s tp vp zp xp n z k ops pk lay
  let c : WalkCursor d := ⟨fuel,z,ops,pk⟩
  have loop := whileRuns Walk.remaining Walk.iteration D P WalkCursor.left (walkNext B t V n) ctlD
    (fun _ _ h => h.left) (fun _ _ h => h.reset) dec step c
  exact SlideCount.retain loop (by rfl) (fun _ _ h fr _ => h.frame.keep fr)

structure WalkInput {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp xp n fuel : ℕ)
    (z : Coeff d) (ops pk : ℕ) (a : Memory) : Prop where
  prices : Face.Input B t V p s tp vp a
  currentPtr : a current.val=(zp : ℤ)
  residualPtr : a MV.residual.val=(xp : ℤ)
  scaleVal : a Walk.scale.val=(n : ℤ)
  fuelVal : a Walk.fuel.val=(fuel : ℤ)
  vector : CoeffAt a zp z
  bill : MV.Ledger a ops pk

private def save : Ops := [mov Walk.originalT target,mov Walk.savedWidth wt,mov Walk.remaining Walk.fuel]

private theorem saveU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp xp n fuel : ℕ)
    (z : Coeff d) (ops pk : ℕ) (lay : Walk.Arrangement B V p s tp vp zp xp) :
    Fragment (block save) Walk.savedRegs (WalkInput B t V p s tp vp zp xp n fuel z ops pk)
      (WalkLive B t V p s tp vp zp xp n z fuel ops pk) := by
  apply scalarU _ [(165,tp),(153,pwidth t),(175,fuel),(44,0)] (by rfl)
    (fun _ h => ⟨h.prices.pointPtr,h.prices.pointWidth,h.fuelVal,h.prices.literals.1,trivial⟩)
  intro a h
  let b := evalBlock save a
  have st := Physical.blockRun save a (by simp [save,mov,Named.Op.lower])
  have ab : SameOutside Walk.savedRegs a b := evalBlock_frame (by
    simp [save,Walk.savedRegs,mov,Walk.originalT,Walk.savedWidth,Walk.remaining,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have src := CVP.keep_input h.prices ab (by decide) (by decide)
  have ptr : a 165=(tp : ℤ) := h.prices.pointPtr
  have width : a 153=(pwidth t : ℤ) := h.prices.pointWidth
  have fv : a 175=(fuel : ℤ) := h.fuelVal
  refine ⟨_,st,ab,⟨lay,src.matrix,src.point,src.vecs,src.above,?_,?_,src.listPtr,src.listLen,
    (ab _ (by decide)).trans h.currentPtr,(ab _ (by decide)).trans h.residualPtr,src.basisWidth,
    (ab _ (by decide)).trans h.scaleVal,src.literals⟩,h.vector.bank ab (by decide),?_,h.bill.keep ab (by decide) (by decide)⟩ <;>
    simp [b,save,Walk.originalT,Walk.savedWidth,Walk.remaining,Walk.fuel,mov,zero,target,wt,evalBlock,
      Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ptr,width,fv,h.prices.literals.1]

theorem walkU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp xp n fuel : ℕ)
    (z : Coeff d) (ops pk : ℕ) (lay : Walk.Arrangement B V p s tp vp zp xp) :
    let r := C5.walk B V t n fuel z
    Fragment Walk.body (Walk.bodyWrites m d zp xp) (WalkInput B t V p s tp vp zp xp n fuel z ops pk)
      (fun u => CoeffAt u zp r.out ∧ MV.Ledger u (ops+r.localOps) (max pk r.peak) ∧ Face.Input B t V p s tp vp u) := by
  intro r
  apply Path.fragment (fun _ h => Walk.body_path h.prices lay n fuel z h.currentPtr h.residualPtr h.scaleVal
    h.fuelVal h.vector ops pk h.bill)
  intro a h
  obtain ⟨b,entry,_,hb⟩ := Path.run (saveU B t V p s tp vp zp xp n fuel z ops pk lay) a h
  let P := WalkLive B t V p s tp vp zp xp n z fuel ops pk
  let F := Walk.Frame B t V p s tp vp zp xp n
  let D := Walk.iterationWrites m d zp xp
  let loop := Named.Stmt.ifPos Walk.remaining (.whilePos Walk.remaining Walk.iteration) (op (inc ledger))
  have middle : Fragment loop D P F := by
    by_cases on : 0<fuel
    · exact Fragment.yes (x := (fuel : ℤ)) (by exact_mod_cast on) (fun _ h => h.left)
        (walkLoopU B t V p s tp vp zp xp n z fuel ops pk lay)
    · have ctlD : ctl∈D := Finset.mem_union_left _ (by decide : ctl∈Walk.iterationRegs)
      apply Fragment.no (x := (fuel : ℤ)) (by exact_mod_cast on) (fun _ h => h.left) ctlD
        (fun a h => h.keep ((SameOutside.refl D a).update ctlD 1))
      apply scalarU _ [(216,ops),(45,1)] (by rfl) (fun _ h => ⟨h.bill.1,h.frame.literals.2.1,trivial⟩)
      intro u hu
      obtain ⟨v,path,small⟩ := flat_path (op (inc ledger)) (W := {216}) (by decide) u
      have fr := small.mono ((show {216}⊆Walk.iterationRegs by decide).trans (show Walk.iterationRegs⊆D from Finset.subset_union_left))
      exact ⟨v,path,fr,hu.frame.keep fr⟩
  obtain ⟨c,go,_,hc⟩ := Path.run middle b hb
  let tail := seqs [block [mov target Walk.originalT,mov wt Walk.savedWidth]]
  obtain ⟨u,back⟩ := scalarPath tail [(176,tp),(180,pwidth t),(44,0)] c (by rfl)
    (fun j => ⟨(hc j).homeT,(hc j).homeWidth,(hc j).literals.1,trivial⟩)
  exact ⟨_,entry.seq (go.seq back)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
