import LinftySVP.Layered.Impl.ReduceBasis.MVFaceState
import LinftySVP.Layered.Impl.ReduceBasis.MVCoeffWidth
import LinftySVP.Layered.Impl.ReduceBasis.MVStraight
import LinftySVP.Layered.Impl.ReduceBasis.MVSequence

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Face
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def beforeSelect : Finset ℕ := (locals 112 ∪ {138,139,154}) ∪ billWrites

/-- The width measurement executes for every memory satisfying the input contract.
When the incoming ledger is known, the same execution supplies the debit. -/
theorem metricFee {d p wB wT : ℕ} {a : Memory} (ptr : R) (z : Coeff d)
    (data : CoeffAt a p z) (arg : a ptr.val=(p : ℤ)) (dim : a rank.val=(d : ℤ)) (lit : Literals a)
    (bw : a wb.val=(wB : ℤ)) (tw : a wt.val=(wT : ℤ)) (ph : 67≤ptr.val := by decide)
    (ne : ptr.val≠139 := by decide) :
    ∃ g, Physical (seqs [coeffWidth ptr 139,block [.add widthArg wb wt,.add widthArg widthArg 139],charge]) a g ∧
      SameOutside ((locals 67 ∪ {139,154}) ∪ billWrites) a g ∧
      ∀ {ops pk}, Ledger a ops pk → Ledger g (ops+arithmeticFee (wB+wT+zwidth z)) (max pk (wB+wT+zwidth z)) := by
  obtain ⟨e,measure,ae,width⟩ := coeffWidth_path ptr 139 p z a ph (by decide) ne (by decide) lit dim arg data
  let os : Ops := [.add widthArg wb wt,.add widthArg widthArg 139]
  let f := evalBlock os e
  obtain ⟨sum,ef⟩ := Physical.blockFrame os e {154}
  have wbE : e 152=(wB : ℤ) := (ae _ (by decide)).trans bw
  have wtE : e 153=(wT : ℤ) := (ae _ (by decide)).trans tw
  change e 139=(zwidth z : ℤ) at width
  have fee : f widthArg.val=((wB+wT+zwidth z : ℕ) : ℤ) := by
    simp [f,os,widthArg,wb,wt,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,wbE,wtE,width]
  have af : SameOutside (locals 67 ∪ {139,154}) a f := (ae.mono (by decide)).trans (ef.mono (by decide))
  obtain ⟨g,bill,fg⟩ := flat_path charge (W := billWrites) (by decide) f
  refine ⟨g,measure.seq (sum.seq (bill.seq (Physical.skip _))),af.union_trans fg,fun {ops pk} cash => ?_⟩
  obtain ⟨u,run,_,paid⟩ := charge_path f _ ops pk fee (cash.keep af (by decide) (by decide))
    (local_literals (af.mono (by decide : locals 67 ∪ ({139,154} : Finset ℕ) ⊆ locals 155)) lit)
  obtain ⟨budget,go⟩ := bill
  obtain ⟨_,steps,_⟩ := go budget.window budget.fits_window
  exact (run.memory steps).symm ▸ paid

theorem visitPrefix {m d B t V p s tp vp a} (input : @Input m d B t V p s tp vp a)
    (i : Fin V.length) (ix : a 136=(i.val : ℤ)) :
    let n := width B+pwidth t+zwidth V[i]
    ∃ g, Physical (seqs [block [.mul 138 136 rank,.add 138 facets 138],ratioCode target 138,coeffWidth 138 139,
      block [.add widthArg wb wt,.add widthArg widthArg 139],charge]) a g ∧ SameOutside beforeSelect a g ∧
      g 138=((vp+i.val*d : ℕ) : ℤ) ∧ Rational.Pair g 108 (faceRatio B t V[i]) ∧
      ∀ {ops pk}, Ledger a ops pk → Ledger g (ops+arithmeticFee n) (max pk n) := by
  intro n
  let z := V[i]
  let ptr := vp+i.val*d
  let ops : Ops := [.mul 138 136 rank,.add 138 facets 138]
  let b := evalBlock ops a
  obtain ⟨start, ab⟩ := Physical.blockFrame ops a {138}
  have ctx := input.keep (ab.mono (by decide))
  have base : b 138=(ptr : ℤ) := by
    have a161 : a 161=(d : ℤ) := input.matrix.columns
    have a166 : a 166=(vp : ℤ) := input.listPtr
    simp [b,ops,rank,facets,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ix,a161,a166,ptr]
  have mat : MetricInput B t z target 138 p s tp ptr b :=
    ⟨ctx.matrix,ctx.point,ctx.vecs i,ctx.pointPtr,base,ctx.literals⟩
  obtain ⟨c,evalRatio,bc,score⟩ := ratio_path B t z target 138 mat (by decide) (by decide)
  have oldC := input.keep ((ab.mono (by decide)).trans (bc.mono (by decide)))
  have cp := (bc 138 (by decide)).trans base
  obtain ⟨g,fee,cg,paid⟩ := metricFee 138 z (oldC.vecs i) cp oldC.matrix.columns oldC.literals oldC.basisWidth oldC.pointWidth
  have ac : SameOutside (locals 112 ∪ {138}) a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  exact ⟨g,start.seq (evalRatio.seq fee),(ac.mono (by decide)).trans (cg.mono (by decide)),(cg _ (by decide)).trans cp,
    keepPair cg (by decide) (by decide) score,fun cash => paid (cash.keep ac (by decide) (by decide))⟩

theorem visit_path {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (i : Fin V.length)
    {p s tp vp a} (input : Input B t V p s tp vp a) (ix : a 136=(i.val : ℤ))
    (r : Run (ℚ × Coeff d)) (old : Selected r.out a) (meter : Ledger a r.localOps r.peak) :
    ∃ b, Physical visit a b ∧ SameOutside visitWrites a b ∧ Selected (absorb B t r V[i]).out b ∧
      Ledger b (absorb B t r V[i]).localOps (absorb B t r V[i]).peak := by
  obtain ⟨g,run,ag,addr,score,paid⟩ := visitPrefix input i ix
  have h := input.keep (ag.mono (by decide))
  obtain ⟨u,choose,gu,selected⟩ := choose_path r.out (faceRatio B t V[i]) V[i] g
    (old.keep ag (by decide) (by decide) (by decide) (by decide)) score addr (h.vecs i) h.literals
  exact ⟨u,Physical.append (ys := [chooseCode]) run (choose.seq (Physical.skip _)),
    (ag.mono (by decide)).trans (gu.mono (by decide)),selected,(paid meter).keep gu (by decide) (by decide)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Face
