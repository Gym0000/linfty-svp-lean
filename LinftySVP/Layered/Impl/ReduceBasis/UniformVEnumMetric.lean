import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumArithmetic

/-! The metric loops include general (possibly null) target pointers and
arbitrary physical row stride. Both accumulators of the face ratio are
initialized and advanced before the terminal normalized division. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps UniformPreparedScore
open FasterSVP.GDD26
set_option maxRecDepth 12000

private theorem rinit (P : Memory → Prop) :
    Fragment (block (qset metric 0 ++ qset 110 0)) {108,109,110,111} P
      (fun u => Rational.Pair u 108 0 ∧ Rational.Pair u 110 0) := by
  apply Fragment.uniformBlock (det := by simp [qset,Named.Op.lower])
  · intros; rfl
  · intro u _
    refine ⟨evalBlock_frame (by simp [qset,metric,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    constructor <;> constructor <;> simp [qset,metric,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

theorem scoreU {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (tr zr : R) (p s tp zp : ℕ)
    (th : 110≤tr.val) (zh : 110≤zr.val) :
    Fragment (scoreCode tr zr) (locals 110) (MetricInput B t z tr zr p s tp zp)
      (fun v => Rational.Pair v 108 (C5.score B t z)) := by
  let K := MetricInput B t z tr zr p s tp zp
  let D := locals 110
  let W := (D.erase 100).erase 101
  let f (i : Fin m) := (t i+position B z i)^2
  let I (j : ℕ) (u : Memory) := K u ∧ Rational.Pair u 108 (qsum f j)
  have keepK {u v : Memory} {E : Finset ℕ} (h : K u) (sub : E⊆D) (fr : SameOutside E u v) : K v :=
    h.keep (by decide : 110≤160) th zh (fr.mono sub)
  have keepI {u v : Memory} {j : ℕ} {E : Finset ℕ} (h : I j u) (sub : E⊆D) (fr : SameOutside E u v)
      (ha : 108∉E) (hb : 109∉E) : I j v :=
    ⟨keepK h.1 sub fr,keepPair fr ha hb h.2⟩
  let row := fun (tr zr : R) => seqs ([positionRow 100 zr,getQ 102 tr 100] ++ scoreRowParts)
  have each (i : Fin m) : Fragment (row tr zr) W
      (fun u => I i.val u ∧ u 100=(i.val : ℤ) ∧ u 101=((m-i.val : ℕ) : ℤ) ∧ u 45=1) (I (i.val+1)) := by
    let mid (u : Memory) := I i.val u ∧ Rational.Pair u 90 (position B z i) ∧ Rational.Pair u 102 (t i)
    have rd : Fragment (.seq (positionRow 100 zr) (getQ 102 tr 100)) W (fun u => I i.val u ∧ u 100=(i.val : ℤ) ∧ u 101=((m-i.val : ℕ) : ℤ) ∧ u 45=1) mid := by
      apply SlideCount.retain ((metricReadU B t z tr zr p s tp zp i (by omega) (by omega)).weaken
        (P' := fun u => I i.val u ∧ u 100=(i.val : ℤ) ∧ u 101=((m-i.val : ℕ) : ℤ) ∧ u 45=1)
        (fun _ h => ⟨h.1.1,h.2.1⟩) (fun _ => id)) (by decide)
      intro a b h fr val
      exact ⟨keepI h.1 (by decide) fr (by decide) (by decide),val⟩
    have ar : Fragment (seqs scoreRowParts) W mid (I (i.val+1)) := by
      apply SlideCount.retain ((scoreRowU (position B z i) (t i) (qsum f i.val)).weaken
        (P' := mid) (fun _ h => ⟨h.1.1.literals,h.2.1,h.2.2,h.1.2⟩) (fun _ => id)) (by decide)
      intro a b h fr v
      exact ⟨keepK h.1.1 (by decide) fr,by rw [qsum_next f i]; simpa only [f,pow_two] using v⟩
    apply Fragment.equiv (rd.seq ar)
    intro pc
    simp only [row,List.cons_append,List.nil_append,seqs,List.foldr_cons,Grid.Link.fragment_seq,Grid.Link.size_seq,
      Nat.add_assoc,List.append_assoc]
  have loop := UniformSupport.times 100 101 rows (row tr zr) m I W (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (fun j _ _ fr h => keepI h (by decide) fr (by decide) (by decide)) each
  have first : Fragment (block (qset metric 0)) D K
      (fun v => I 0 v ∧ v rows.val=(m : ℤ) ∧ v 44=0 ∧ v 45=1) := by
    apply SlideCount.retain (pairZeroU metric (by decide) K) (by decide)
    intro a b h fr z
    have ctx := keepK h (by decide) fr
    exact ⟨⟨ctx,by simpa [metric] using z⟩,ctx.matrix.height,ctx.literals.1,ctx.literals.2.1⟩
  have lp := SlideCount.retain loop (by decide : _ ⊆ D) (fun _ _ _ _ h => h)
  have path := first.seq (lp.seq (SlideSwitch.skip D _))
  apply (UniformPreparedPick.both (t := scoreCode tr zr) path (Q := fun v => Rational.Pair v 108 (C5.score B t z)) ?_).weaken
    (fun _ => id) (fun _ h => h.2)
  intro u h
  exact score_path B t z tr zr h th zh

theorem ratioU {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (tr zr : R) (p s tp zp : ℕ)
    (th : 112≤tr.val) (zh : 112≤zr.val) :
    Fragment (ratioCode tr zr) (locals 112) (MetricInput B t z tr zr p s tp zp)
      (fun v => Rational.Pair v 108 (faceRatio B t z)) := by
  let K := MetricInput B t z tr zr p s tp zp
  let D := locals 112
  let W := (D.erase 100).erase 101
  let f (i : Fin m) := t i*position B z i
  let g (i : Fin m) := (position B z i)^2
  let I (j : ℕ) (u : Memory) := K u ∧ Rational.Pair u 108 (qsum f j) ∧ Rational.Pair u 110 (qsum g j)
  have keepK {u v : Memory} {E : Finset ℕ} (h : K u) (sub : E⊆D) (fr : SameOutside E u v) : K v :=
    h.keep (by decide : 112≤160) th zh (fr.mono sub)
  have keepI {u v : Memory} {j : ℕ} {E : Finset ℕ} (h : I j u) (sub : E⊆D) (fr : SameOutside E u v)
      (ha : 108∉E) (hb : 109∉E) (hc : 110∉E) (hd : 111∉E) : I j v :=
    ⟨keepK h.1 sub fr,keepPair fr ha hb h.2.1,keepPair fr hc hd h.2.2⟩
  let row := fun (tr zr : R) => seqs ([positionRow 100 zr,getQ 102 tr 100] ++ ratioRowParts)
  have each (i : Fin m) : Fragment (row tr zr) W
      (fun u => I i.val u ∧ u 100=(i.val : ℤ) ∧ u 101=((m-i.val : ℕ) : ℤ) ∧ u 45=1) (I (i.val+1)) := by
    let mid (u : Memory) := I i.val u ∧ Rational.Pair u 90 (position B z i) ∧ Rational.Pair u 102 (t i)
    have rd : Fragment (.seq (positionRow 100 zr) (getQ 102 tr 100)) W (fun u => I i.val u ∧ u 100=(i.val : ℤ) ∧ u 101=((m-i.val : ℕ) : ℤ) ∧ u 45=1) mid := by
      apply SlideCount.retain ((metricReadU B t z tr zr p s tp zp i (by omega) (by omega)).weaken
        (P' := fun u => I i.val u ∧ u 100=(i.val : ℤ) ∧ u 101=((m-i.val : ℕ) : ℤ) ∧ u 45=1)
        (fun _ h => ⟨h.1.1,h.2.1⟩) (fun _ => id)) (by decide)
      intro a b h fr val
      exact ⟨keepI h.1 (by decide) fr (by decide) (by decide) (by decide) (by decide),val⟩
    have ar : Fragment (seqs ratioRowParts) W mid (I (i.val+1)) := by
      apply SlideCount.retain ((ratioRowU (position B z i) (t i) (qsum f i.val) (qsum g i.val)).weaken
        (P' := mid) (fun _ h => ⟨h.1.1.literals,h.2.1,h.2.2,h.1.2⟩) (fun _ => id)) (by decide)
      intro a b h fr v
      exact ⟨keepK h.1.1 (by decide) fr,by simpa only [qsum_next f i] using v.1,
        by rw [qsum_next g i]; simpa only [g,pow_two] using v.2⟩
    apply Fragment.equiv (rd.seq ar)
    intro pc
    simp only [row,List.cons_append,List.nil_append,seqs,List.foldr_cons,Grid.Link.fragment_seq,Grid.Link.size_seq,
      Nat.add_assoc,List.append_assoc]
  have loop := UniformSupport.times 100 101 rows (row tr zr) m I W (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (fun j _ _ fr h => keepI h (by decide) fr (by decide) (by decide) (by decide) (by decide)) each
  have first : Fragment (block (qset metric 0 ++ qset 110 0)) D K
      (fun v => I 0 v ∧ v rows.val=(m : ℤ) ∧ v 44=0 ∧ v 45=1) := by
    apply SlideCount.retain (rinit K) (by decide)
    intro a b h fr z
    have ctx := keepK h (by decide) fr
    exact ⟨⟨ctx,by simpa using z⟩,ctx.matrix.height,ctx.literals.1,ctx.literals.2.1⟩
  have lp := SlideCount.retain loop (by decide : _ ⊆ D) (fun _ _ _ _ h => h)
  have finish := SlideCount.retain ((ratioFinishU (qsum f m) (qsum g m)).weaken
    (P' := I m) (fun _ h => ⟨h.1.literals,h.2⟩) (fun _ => id)) (by decide : _⊆D) (fun _ _ _ _ h => h)
  have path := first.seq (lp.seq finish)
  apply (UniformPreparedPick.both (t := ratioCode tr zr) path (Q := fun v => Rational.Pair v 108 (faceRatio B t z)) ?_).weaken
    (fun _ => id) (fun _ h => h.2)
  intro u h
  exact ratio_path B t z tr zr h th zh

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
