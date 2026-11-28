import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumVectors
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumMeter
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumMetric
import LinftySVP.Layered.Impl.ReduceBasis.MVRelaxBody

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
set_option maxRecDepth 12000

theorem addWordU (dst a b : R) (x y : ℤ) :
    Fragment (op (.add dst a b)) {dst.val} (fun u => u a.val=x ∧ u b.val=y) (fun v => v dst.val=x+y) := by
  apply SlideSwitch.atom (det := by simp [Named.Op.lower])
  · intro u v h g; simp [atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1,h.2,g.1,g.2]
  · intro u h
    simp [Named.Op.lower,bank,Op.eval,h.1,h.2]
    exact (SameOutside.refl _ _).update (by simp) _

theorem subWordU (dst a b : R) (x y : ℤ) :
    Fragment (op (.sub dst a b)) {dst.val} (fun u => u a.val=x ∧ u b.val=y) (fun v => v dst.val=x-y) := by
  apply SlideSwitch.atom (det := by simp [Named.Op.lower])
  · intro u v h g; simp [atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1,h.2,g.1,g.2]
  · intro u h
    simp [Named.Op.lower,bank,Op.eval,h.1,h.2]
    exact (SameOutside.refl _ _).update (by simp) _

theorem trialU {m d} (B : Mat m d) (t : Point m) (x y : Coeff d) (lo : ℚ) (A : Table d)
    (p s tp xp yp dp tb : ℕ) (layout : Relax.Placement B p s tp xp yp dp tb) :
    Fragment (seqs Relax.trialParts) (Relax.trialArea dp d) (Relax.Input B t x y lo A p s tp xp yp dp tb)
      (fun e => CoeffAt e dp (x+y) ∧ e Relax.key.val=(C5.parity (x+y) : ℤ) ∧ Rational.Pair e Relax.q.val (C5.score B t (x+y))) := by
  apply Path.fragment (fun _ h => Relax.trial_path h)
  intro a h
  have hi := layout.above
  let z := x+y
  obtain ⟨b,add,ab,vec⟩ := Path.run (addZU trial Relax.u Relax.v dp xp yp x y hi (by decide) (by decide) (by decide)
    (ReadableDuring.left layout.left) (ReadableDuring.left layout.right)) a (fun j =>
      let v := h j
      ⟨v.dest,v.leftPtr,v.rightPtr,v.prices.matrix.columns,v.prices.matrix.columns,v.prices.literals,v.left,v.right⟩)
  have hb j := (h j).keep ((ab j).mono (Finset.union_subset_union (by decide : vecTemps⊆Relax.registers) (by rfl)))
  obtain ⟨c,key,bc,_⟩ := Path.run (keyU z trial Relax.key dp hi) b
    (fun j => ⟨(hb j).dest,(hb j).prices.matrix.columns,(hb j).prices.literals,vec j⟩)
  have hc j := (hb j).keep ((bc j).mono ((show keyWrites Relax.key⊆Relax.registers by decide).trans Finset.subset_union_left))
  obtain ⟨e,score,ce,value⟩ := Path.run (scoreU B t z target trial p s tp dp (by decide) (by decide)) c
    (fun j => let v := hc j
              ⟨v.prices.matrix,v.prices.point,(vec j).keep (by decide : 256≤257) ((bc j).mono (by decide)),
               v.prices.ptr,v.dest,v.prices.literals⟩)
  let q := C5.score B t z
  obtain ⟨v,finish⟩ := scalarPath (seqs [block (qmov Relax.q metric)]) [(108,q.num),(109,q.den),(44,0)] e (by rfl)
    (fun j => ⟨(value j).num,(value j).den,(ce j 44 (by decide)).trans (hc j).prices.literals.1,trivial⟩)
  exact ⟨_,add.seq (key.seq (score.seq finish))⟩

theorem relaxBillU {m d} (B : Mat m d) (t : Point m) (x y : Coeff d) (lo : ℚ) (A : Table d)
    (p s tp xp yp dp tb ops pk : ℕ) :
    let old := Relax.priorWidth A[C5.parity (x+y)]?.join
    Fragment (seqs Relax.billParts) Relax.chargeWrites
      (fun a => Relax.Input B t x y lo A p s tp xp yp dp tb a ∧ MV.Ledger a ops pk ∧ a Relax.oldWidth.val=(old : ℤ))
      (fun b => MV.Ledger b (ops+arithmeticFee (Relax.price B t x y A)) (max pk (Relax.price B t x y A))) := by
  intro old
  apply Path.fragment (fun _ h => Relax.bill_path h.1 ops pk h.2.1 h.2.2)
  intro a h
  obtain ⟨b,wu,ab,xw⟩ := Path.run (coeffMeterU .left Relax.u (by decide) (by decide) xp x) a
    (fun j => let v := (h j).1; ⟨v.prices.literals,v.prices.matrix.columns,v.leftPtr,v.left⟩)
  have hb j := (h j).1.keep ((ab j).mono ((show insert 140 (locals 67)⊆Relax.registers by decide).trans Finset.subset_union_left))
  obtain ⟨c,wv,bc,yw⟩ := Path.run (coeffMeterU .right Relax.v (by decide) (by decide) yp y) b
    (fun j => let v := hb j; ⟨v.prices.literals,v.prices.matrix.columns,v.rightPtr,v.right⟩)
  let E := locals 67 ∪ {140,141}
  have ac j : SameOutside E (a j) (c j) := ((ab j).mono (by decide : _⊆E)).trans ((bc j).mono (by decide))
  have hc j := (h j).1.keep ((ac j).mono ((show E⊆Relax.registers by decide).trans Finset.subset_union_left))
  let tail := seqs [block [.add widthArg wb wt,.add widthArg widthArg 140,.add widthArg widthArg 141,
    .add widthArg widthArg Relax.oldWidth],charge]
  obtain ⟨u,endRun⟩ := scalarPath tail [(152,width B),(153,pwidth t),(140,zwidth x),(141,zwidth y),(193,old),
      (216,ops),(217,pk),(44,0),(46,2)] c
    (by change (Scalar.check _ ([152,153,140,141,193,216,217,44,46] : List ℕ).toFinset).isSome=true; decide +kernel)
    (fun j => ⟨(hc j).prices.basisWidth,(hc j).prices.pointWidth,(bc j 140 (by decide)).trans (xw j),yw j,
      (ac j 193 (by decide)).trans (h j).2.2,(ac j 216 (by decide)).trans (h j).2.1.1,
      (ac j 217 (by decide)).trans (h j).2.1.2,(hc j).prices.literals.1,(hc j).prices.literals.2.2,trivial⟩)
  exact ⟨_,wu.seq (wv.seq endRun)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
