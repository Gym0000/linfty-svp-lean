import LinftySVP.Layered.Impl.ReduceBasis.MVWalkResidualCostV2
import LinftySVP.Layered.Impl.ReduceBasis.MVWalkPointCostV2

/-! The three instructions groups before the face scan of a walk iteration,
along the same run as `prepare_face`: the residual, the target move and the
residual width meter. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

theorem prepare_count {m d B t V p s tp vp zp xp n a} (h : @Frame m d B t V p s tp vp zp xp n a)
    (z : Coeff d) (vec : CoeffAt a zp z) (L : ℕ) (wb : width B≤L) (wz : zwidth z≤L)
    (wtt : ∀ i, Rational.Width (t i) L) :
    Executed.count (seqs beforeFace) a ≤ residualTime m d L+1+pointTime m (pwidth (t+position B z)) := by
  have hi := h.layout.above
  have dis := h.layout.residual
  have mat : MetricInput B t z originalT current p s tp zp a :=
    ⟨h.matrix,h.point,vec,h.homeT,h.currentPtr,h.literals⟩
  have bounds : Below B p s tp zp xp :=
    ⟨by omega,fun i j => lt_of_lt_of_le (h.layout.basis i j) (by omega),by have := h.layout.point; omega,dis⟩
  obtain ⟨b,compute,ab,out⟩ := residual_path mat residual h.outPtr (by decide) (by decide) (by decide) bounds
  have rc := residual_count mat residual h.outPtr (by decide) (by decide) (by decide) bounds L wb wz wtt
  have narrow {R : Finset ℕ} (hr : R⊆iterationRegs) : R ∪ words xp (2*m) ⊆ iterationWrites m d zp xp :=
    Finset.union_subset_union hr Finset.subset_union_right
  have hb := h.keep (ab.mono (narrow (by decide)))
  let op' := mov target residual
  let c := (op'.lower bank 0).eval b false
  have move := Physical.instruction op' b (by simp [op',mov,Named.Op.lower])
  have bc : SameOutside {165} b c := (SameOutside.refl _ _).update (by decide : 165∈({165} : Finset ℕ)) _
  have hc := hb.keep (bc.mono ((show ({165} : Finset ℕ)⊆iterationRegs by decide).trans Finset.subset_union_left))
  have ptr : c target.val=(xp : ℤ) := by
    have yp : b 170=(xp : ℤ) := hb.outPtr
    simp [c,op',mov,target,residual,zero,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,yp,hb.literals.1]
  have xc := out.keep (by decide : 256≤257) (bc.mono (by decide))
  obtain ⟨e,measure,_,_⟩ := pointWidth_path (t+position B z) target wt xp c (by decide) (by decide) (by decide)
    (by decide) hc.literals hc.matrix.height ptr xc
  have pc := pointWidth_count (t+position B z) target wt xp c (by decide) (by decide) (by decide)
    (by decide) hc.literals hc.matrix.height ptr xc
  have tail := measure.seq (Physical.skip _)
  have mt := move.seq tail
  change Executed.count (.seq (residualTo residual originalT current) (.seq (.atom op')
    (.seq (pointWidth target wt) .skip))) a ≤ _
  have one : Executed.count (Named.Stmt.atom op') b=1 := Executed.atom op' b (by simp [op',mov,Named.Op.lower])
  rw [Executed.seq compute mt,Executed.seq move tail,Executed.seq measure (Physical.skip _),Executed.skip,one]
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
