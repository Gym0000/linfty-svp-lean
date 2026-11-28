import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumMetric
import LinftySVP.Layered.Impl.ReduceBasis.MVWalkFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps UniformPreparedScore
set_option maxRecDepth 12000

private theorem putResidual (p i : ℕ) (x : ℚ) (hp : 257<p) :
    Fragment (setQ MV.residual 100 104) {48,49,p+2*i,p+2*i+1}
      (fun u => u MV.residual.val=(p : ℤ) ∧ u 100=(i : ℤ) ∧ Rational.Pair u 104 x ∧ u 45=1)
      (fun v => Rational.Pair v (p+2*i) x) := by
  apply UniformSupport.block (det := by simp [qwrite,Named.Op.lower])
  · intro a b h g
    have pa : a 170=(p : ℤ) := h.1
    have pb : b 170=(p : ℤ) := g.1
    have eq : ((p : ℤ)+(i+i)).toNat=p+2*i := by omega
    simp (disch := omega) [qwrite,MV.residual,aux,addr,one,blockBudget,atomBudget,Named.Op.lower,bank,
      Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply,pa,pb,h.2.1,g.2.1,eq,
      h.2.2.1.num,h.2.2.1.den,g.2.2.1.num,g.2.2.1.den,h.2.2.2,g.2.2.2]
  · intro u h
    exact setQ_path MV.residual 100 104 p i x u hp (by decide) (by decide) (by decide) h.1 h.2.1 h.2.2.1 h.2.2.2

theorem residualU {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (p s tp zp dst : ℕ)
    (layout : Below B p s tp zp dst) :
    Fragment (residualTo MV.residual Walk.originalT current) (residualRegs ∪ words dst (2*m))
      (fun u => MetricInput B t z Walk.originalT current p s tp zp u ∧ u MV.residual.val=(dst : ℤ))
      (fun v => PointAt v dst (t+position B z)) := by
  let D := residualRegs ∪ words dst (2*m)
  let W := rowTemps ∪ words dst (2*m)
  let P (u : Memory) := MetricInput B t z Walk.originalT current p s tp zp u ∧ u MV.residual.val=(dst : ℤ)
  have hp := layout.high
  have keep {a b : Memory} (h : P a) (fr : SameOutside D a b) : P b :=
    ⟨h.1.below layout (by decide) (by decide) fr,(fr _ (by simp [D,MV.residual,residualRegs,locals,words,show ctl=256 from rfl]; omega)).trans h.2⟩
  let row := seqs [positionRow 100 current,getQ 102 Walk.originalT 100,qbin .add 104 102 rowValue,setQ MV.residual 100 104]
  have wd : W⊆D := Finset.union_subset_union ((Finset.erase_subset ..).trans (Finset.erase_subset ..)) (by rfl)
  have each (i : Fin m) : Fragment row W
      (fun u => P u ∧ u 100=(i.val : ℤ) ∧ u 101=((m-i.val : ℕ) : ℤ) ∧ u 45=1) P := by
    apply Path.certify
    intro a h
    obtain ⟨b,read,ab,vals⟩ := Path.run (metricReadU B t z Walk.originalT current p s tp zp i (by decide) (by decide)) a
      (fun j => ⟨(h j).1.1,(h j).2.1⟩)
    have small j : SameOutside rowTemps (a j) (b j) := (ab j).mono (by decide)
    have hb j := keep (h j).1 ((small j).mono (Finset.subset_union_left.trans wd))
    obtain ⟨c,add,bc,point⟩ := Path.run (qbinU .add 104 102 rowValue (t i) (position B z i)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) b
      (fun j => ⟨(hb j).1.literals,(vals j).2,(vals j).1⟩)
    have ac j := (small j).trans ((bc j).mono (by decide))
    have hc j := keep (h j).1 ((ac j).mono (Finset.subset_union_left.trans wd))
    obtain ⟨u,put,cu,_⟩ := Path.run (putResidual dst i.val (t i+position B z i) hp) c
      (fun j => ⟨(hc j).2,(ac j 100 (by decide)).trans (h j).2.1,point j,(hc j).1.literals.2.1⟩)
    have sub : ({48,49,dst+2*i.val,dst+2*i.val+1} : Finset ℕ)⊆W := by
      intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl|rfl
      · exact Finset.mem_union_left _ (by decide)
      · exact Finset.mem_union_left _ (by decide)
      all_goals apply Finset.mem_union_right; simp only [words,Finset.mem_Ico]; have := i.isLt; omega
    have au j := ((ac j).mono (show rowTemps⊆W from Finset.subset_union_left)).trans ((cu j).mono sub)
    have run := read.seq (add.seq (put.seq (Path.skip _)))
    refine ⟨u,run.congr ?_,au,fun j => keep (h j).1 ((au j).mono wd)⟩
    intro pc
    simp only [row,seqs,List.foldr_cons,List.foldr_nil,Grid.Link.fragment_seq,Grid.Link.size_seq,Nat.add_assoc,List.append_assoc]
  have free (j : ℕ) (key : j=100 ∨ j=101 ∨ j=45) : j∉W := by
    rcases key with rfl|rfl|rfl <;> simp [W,rowTemps,residualRegs,locals,words,show ctl=256 from rfl] <;> omega
  have ctr : cursors 100 101⊆D := (show cursors 100 101⊆residualRegs by decide).trans Finset.subset_union_left
  have lp := UniformSupport.times 100 101 rows row m (fun _ => P) W (by decide) (by decide) (by decide) (by decide)
    (free _ (by simp)) (free _ (by simp)) (free _ (by simp)) (fun _ _ _ fr h => keep h (fr.mono ctr)) each
  have path := lp.weaken (P' := P) (fun _ h => ⟨h,h.1.matrix.height,h.1.literals.1,h.1.literals.2.1⟩) (fun _ => id)
  apply (UniformPreparedPick.both (t := residualTo MV.residual Walk.originalT current) path (Q := fun v => PointAt v dst (t+position B z)) ?_).weaken
    (fun _ => id) (fun _ h => h.2)
  intro u h
  exact residual_path h.1 MV.residual h.2 (by decide) (by decide) (by decide) layout

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
