import LinftySVP.Layered.Impl.ReduceBasis.MVFilterKeys

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 11000

def compareRegs : Finset ℕ := {47,48,49,139,ctl}
theorem member_decision (q metric' : ℚ) (old : Bool) (m : Memory) (keyQ : Rational.Pair m key.val q) (val : Rational.Pair m metric.val metric')
    (before : m keep.val=Layer.boolWord old) :
    ∃ u, Physical (qlt key metric .skip (op (.const keep 0))) m u ∧ SameOutside compareRegs m u ∧
      u keep.val=Layer.boolWord (old && decide (q< metric')) := by
  obtain ⟨lt,test,fr⟩ := qlt_path keyQ val (by decide) (by decide) (by decide) (by decide)
  by_cases h : q< metric'
  · refine ⟨_,test.seq (Physical.yes (r := flag) (lt.mpr h) (Physical.skip _)),fr.mono (by decide),?_⟩
    simpa [h] using (fr _ (by decide)).trans before
  · let b := evalBlock [.mul addr key (metric+1),.mul aux metric (key+1),.sub flag aux addr] m
    let c := b.update 139 0
    have no := Physical.no (r := flag) (a := (.skip : Text)) (fun x => h (lt.mp x))
      (show Physical (op (.const keep 0)) b c from Physical.instruction _ _ (by simp [Named.Op.lower]))
    refine ⟨_,test.seq no,((fr.mono (by decide : ({47,48,49} : Finset ℕ)⊆compareRegs)).update (by decide) 0).update (by decide) 1,?_⟩
    simp [keep,c,Layer.boolWord,h,Finsupp.update_apply,show ctl=256 from rfl]

def memberRegs := vecTemps∪{49,137,140,154}∪locals 110∪billWrites∪compareRegs

theorem member_path {m d p s bp i zp dp : ℕ} (B : Mat m d) (z x : Coeff d) (q : ℚ) (v : Memory) (mat : BasisAt B p s v)
    (before : ∀ (i : Fin m) (j : Fin d),p+i.val*s+2*j.val+1<dp) (hi : 257<dp) (lit : Literals v)
    (acceptedP : v accepted.val=(bp : ℤ)) (ix : v 211=(i : ℤ)) (cand : v vec.val=(zp : ℤ)) (diffP : v diff.val=(dp : ℤ))
    (zData : CoeffAt v zp z) (xData : CoeffAt v (bp+i*d) x) (zBefore : zp+d≤dp) (above : dp+d≤bp+i*d)
    (wbV : v wb.val=(width B : ℤ)) (widthV : v widthZ.val=(zwidth z : ℤ)) (ref : Rational.Pair v key.val q)
    (old : Bool) (keepV : v keep.val=Layer.boolWord old) (ops pk : ℕ) (cash : Ledger v ops pk) :
    let res := compareMember B (q,z) old x
    ∃ u, Physical testMember v u ∧ SameOutside (memberRegs∪words dp d) v u ∧
      u keep.val=Layer.boolWord res.out ∧ Ledger u (ops+res.localOps) (max pk res.peak) := by
  intro res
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
  let feeOps : Ops := [.add widthArg wb widthZ,.add widthArg widthArg 140]
  let f := evalBlock feeOps e
  obtain ⟨measure, ef⟩ := Physical.blockFrame feeOps e {154}
  let small := locals 110∪insert 140 (locals 67)
  have be : SameOutside small b e := (bc.mono Finset.subset_union_left).trans (ce.mono Finset.subset_union_right)
  have ew : e 152=(width B : ℤ) := (be _ (by decide)).trans ((regs wb (by decide)).trans wbV)
  have ez : e 138=(zwidth z : ℤ) := (be _ (by decide)).trans ((regs widthZ (by decide)).trans widthV)
  change e 140=(zwidth x : ℤ) at wx
  have fee : f widthArg.val=((width B+zwidth z+zwidth x : ℕ) : ℤ) := by
    simp [f,feeOps,widthArg,wb,widthZ,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ew,ez,wx]
  let G := small∪({154} : Finset ℕ)
  have bf : SameOutside G b f := (be.mono Finset.subset_union_left).trans (ef.mono Finset.subset_union_right)
  obtain ⟨g,charge,fg,billed⟩ := charge_path f _ ops pk fee ((Ledger.mk ((regs ledger (by decide)).trans cash.1)
    ((regs peak (by decide)).trans cash.2)).keep bf (by decide) (by decide)) (local_literals (bf.mono (by decide : G⊆locals 155)) lb)
  let K := G∪billWrites
  have bg : SameOutside K b g := (bf.mono Finset.subset_union_left).trans (fg.mono Finset.subset_union_right)
  have oldKey : Rational.Pair b 144 q := ⟨(regs 144 (by decide)).trans ref.num,(regs 145 (by decide)).trans ref.den⟩
  have cmp := keepPair fg (by decide) (by decide) (keepPair ef (by decide) (by decide) (keepPair ce (by decide) (by decide) comp))
  obtain ⟨u,compare,gu,answer⟩ := member_decision q (C5.score B 0 y) old g (keepPair bg (by decide) (by decide) oldKey) cmp
    ((bg _ (by decide)).trans ((regs keep (by decide)).trans keepV))
  have all := ((vb.mono (Finset.union_subset_union (by decide : T⊆memberRegs) (by rfl))).trans
    (bg.mono ((show K⊆memberRegs by decide).trans Finset.subset_union_left))).trans (gu.mono ((show compareRegs⊆memberRegs by decide).trans Finset.subset_union_left))
  exact ⟨_,first.seq (vector.seq (score.seq (bit.seq (measure.seq (charge.seq (compare.seq (Physical.skip _))))))),all,answer,billed.keep gu (by decide) (by decide)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
