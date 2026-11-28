import LinftySVP.Layered.Impl.ReduceBasis.MVRelaxPartsDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVFilterMember
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerInsertDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit ArrayKernel C5
set_option maxRecDepth 10000

theorem difference_width {d} (x z : Coeff d) :
    zwidth ((2 : ℤ) • x-z) ≤ 2*zwidth x+zwidth z := by
  have neg : zwidth (-z)=zwidth z := by simp [C5.zwidth]
  have eq : (2 : ℤ) • x-z=(x+x)+(-z) := by abel
  rw [eq]; have bound := zwidth_add (x+x) (-z); rw [neg] at bound
  have sum := zwidth_add x x; omega

/-- The score of the formed difference and the full physical comparison
are charged to this specific previously accepted vector. -/
theorem member_debit {m d p s bp i zp dp : ℕ} (B : Mat m d) (z x : Coeff d) (v : Memory) (mat : BasisAt B p s v)
    (before : ∀ (i : Fin m) (j : Fin d),p+i.val*s+2*j.val+1<dp) (hi : 257<dp) (lit : Literals v)
    (acceptedP : v accepted.val=(bp : ℤ)) (ix : v 211=(i : ℤ)) (cand : v vec.val=(zp : ℤ)) (diffP : v diff.val=(dp : ℤ))
    (zData : CoeffAt v zp z) (xData : CoeffAt v (bp+i*d) x) (zBefore : zp+d≤dp) (above : dp+d≤bp+i*d) :
    4*(13+Executed.count testMember v) ≤ arithmeticFee (width B+zwidth z+zwidth x) := by
  let os : Ops := [.mul aux 211 rank,.add member accepted aux]
  let a := evalBlock os v
  let W : Finset ℕ := {49,137}
  have first :=  Physical.blockRun os v (by simp [os,Named.Op.lower])
  have va := evalBlock_frame (ops := os) (m := v) (d := W) (by simp [os,W,aux,member,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have vv : v 209=(bp : ℤ) := acceptedP
  have rankV : v 161=(d : ℤ) := mat.columns
  have ptr : a member.val=((bp+i*d : ℕ) : ℤ) := by simp [a,os,member,accepted,aux,rank,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,vv,ix,rankV]
  have la := local_literals (va.mono (by decide : W⊆locals 138)) lit
  obtain ⟨b,vector,ab,diffVal⟩ := difference_path x z hi ptr ((va _ (by decide)).trans cand) ((va _ (by decide)).trans diffP)
    ((va _ (by decide)).trans rankV) la (xData.keep (by decide : 256≤257) (va.mono (by decide))) (zData.keep (by decide : 256≤257) (va.mono (by decide)))
    (ReadableDuring.right above) (ReadableDuring.left zBefore)
  let T := W∪vecTemps
  have vb : SameOutside (T∪words dp d) v b := (va.mono ((show W⊆T by decide).trans Finset.subset_union_left)).trans
    (ab.mono (Finset.union_subset_union (by decide : vecTemps⊆T) (by rfl)))
  have regs (i : R) (free : i.val∉T) := vb i.val (Finset.notMem_union.mpr ⟨free,fun x => by have lo := (Finset.mem_Ico.mp x).1; have := i.isLt; omega⟩)
  have mb := Height.keep_basis_below mat before hi vb (by decide) (by decide) (fun _ x => (Finset.mem_Ico.mp x).1)
  have lb := vector_literals hi ab la
  let y := (2 : ℤ) • x-z
  obtain ⟨c,score,bc,comp⟩ := origin_score_path B y diff mb diffVal ((regs diff (by decide)).trans diffP) lb (by decide)
  have xB : CoeffAt b (bp+i*d) x := xData.untouched vb (by intro j; exact Finset.notMem_union.mpr ⟨fun mem => by
    have := (Finset.mem_Ico.mp ((show T⊆Face.bankArea by decide) mem)).2; omega,fun mem => by have := (Finset.mem_Ico.mp mem).2; omega⟩)
  obtain ⟨e,bit,ce,wx⟩ := coeffWidth_path member 140 (bp+i*d) x c (by decide) (by decide) (by decide) (by decide)
    (local_literals bc lb) ((bc _ (by decide)).trans mb.columns) ((bc _ (by decide)).trans ((outside_cursor hi ab member (by decide)).trans ptr))
    (xB.keep (by decide : 110≤257) bc)
  let K := C5.width B+zwidth z+zwidth x
  have wbK : C5.width B≤K := by dsimp [K]; omega
  have wx : zwidth x≤K := by dsimp [K]; omega
  have wy : zwidth y≤2*K := by have := difference_width x z; dsimp only [K,y]; omega
  have sc := origin_count B y diff mb diffVal ((regs diff (by decide)).trans diffP) lb (by decide) (2*K) (by omega) wy
  have dc := difference_count hi ((va _ (by decide)).trans diffP) ((va _ (by decide)).trans rankV) la
  change Executed.count difference a≤5+17*d at dc
  have wc := coeffWidth_count member 140 (bp+i*d) x c (by decide) (by decide) (by decide) (by decide)
    (local_literals bc lb) ((bc _ (by decide)).trans mb.columns) ((bc _ (by decide)).trans ((outside_cursor hi ab member (by decide)).trans ptr))
    (xB.keep (by decide : 110≤257) bc)
  let tail := seqs [block [.add widthArg wb widthZ,.add widthArg widthArg 140],charge,qlt key metric .skip (op (.const keep 0))]
  obtain ⟨_,endRun,ec⟩ := straight_count (t := tail) (n := 20) rfl e
  let suffix := bit.seq endRun
  have frame := vector.seq (score.seq suffix)
  have full : Executed.count testMember v ≤ 27+17*d+scoreTime m d (2*K)+SlideMemory.vectorFee d (zwidth x) := by
    change Executed.count (.seq (block os) (.seq difference (.seq (scoreCode zero diff) (.seq (coeffWidth member 140) tail)))) v≤_
    rw [Executed.seq first frame,Executed.seq vector (score.seq suffix),Executed.seq score suffix,
      Executed.seq bit endRun,Executed.block os _ (by simp [os,Named.Op.lower])]
    change 2+(_+(_+(_+_)))≤_; omega
  have ve : SlideMemory.vectorFee d (zwidth x) ≤ SlideMemory.vectorFee d (2*K) := by
    dsimp only [SlideMemory.vectorFee,SlideMeasure.cost]; gcongr; omega
  have cap := two_scores_debit m d K (by unfold C5.width at wbK; omega) (by unfold C5.width at wbK; omega)
    (by dsimp [K,C5.width,zwidth]; omega)
  change _ ≤ arithmeticFee K; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
