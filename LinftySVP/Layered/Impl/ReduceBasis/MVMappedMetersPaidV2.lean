import LinftySVP.Layered.Impl.ReduceBasis.MVWidthCostV2
import LinftySVP.Layered.Impl.ReduceBasis.MVMappedAdminV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallMeterDebit

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
open Algorithm Structured Kit ArrayKernel C5
open private add_path from LinftySVP.Layered.Impl.ReduceBasis.MVMappedCharge
set_option maxRecDepth 12000

theorem meters_count {m d} (B : Mat m d) (s : Run (Change d)) {fp up desc n u}
    (high : 257<fp) (hu : 257<up) (h : Selection B s fp up desc n u) :
    let z := (svpPrepared (applyChange B s.out)).out
    Executed.count (seqs [joinCost,measure]) u ≤ 25+
      SlideMemory.matrixFee d d (width (SlideWire.changeGrid s.out))+SlideMemory.vectorFee d (zwidth z) := by
  intro z
  let C := applyChange B s.out
  let t := svpPrepared C
  obtain ⟨sp,zp,vec⟩ := h.selected
  have save {v w D} (fr : SameOutside D v w) (sub : D⊆costRegs) (old : Saved B s fp up desc n v) :
      Saved B s fp up desc n w := old.keep fr (by
    intro i hit bad; have ix := sub bad
    simp [keptCells,keptRegs] at hit
    have cr : costRegs ⊆ (Finset.Ico 10 253 \ {249,250,251}) ∪ {ctl} := by decide
    have it := cr ix
    simp [show ctl=256 from rfl] at it; omega)
  obtain ⟨a,join,fa,sum⟩ := join_path s.localOps s.peak t.localOps t.peak u h.saved.oldOps h.saved.oldPeak h.cash h.lit.1
  have sa := save fa (by exact Finset.subset_union_left) h.saved
  have da := (fa 161 (by decide)).trans h.dim
  have la := local_literals (fa.mono (by decide : joinWrites⊆locals 256)) h.lit
  obtain ⟨prep,fb,mat,base⟩ := change_path B s hu high sa da ((fa 152 (by decide)).trans h.widthC) la.1
  let b := evalBlock changeOps a
  have lb : Literals b := ⟨(fb _ (by decide)).trans la.1,(fb _ (by decide)).trans la.2.1,(fb _ (by decide)).trans la.2.2⟩
  obtain ⟨c,wU,fc,cw⟩ := basisWidth_path (SlideWire.changeGrid s.out) up (2*d) b mat lb
  rw [change_width] at cw
  obtain ⟨acc,fd,subtotal⟩ := add_path 252 252 152 c
  let e := c.update 252 (c 252+c 152)
  let E := joinWrites ∪ changeWrites ∪ widthWrites ∪ {252}
  have ue : SameOutside E u e := (((fa.mono Finset.subset_union_left).trans (fb.mono Finset.subset_union_right)).mono
    Finset.subset_union_left |>.trans (fc.mono Finset.subset_union_right)).mono Finset.subset_union_left |>.trans (fd.mono Finset.subset_union_right)
  have bankE : E⊆Face.bankArea := by decide
  have litE : Literals e := ⟨(ue _ (by decide)).trans h.lit.1,(ue _ (by decide)).trans h.lit.2.1,(ue _ (by decide)).trans h.lit.2.2⟩
  obtain ⟨f,zw,fe,sizeZ⟩ := coeffWidth_path 146 139 sp t.out e (by decide) (by decide) (by decide) (by decide)
    litE ((ue _ (by decide)).trans h.dim) ((ue _ (by decide)).trans zp) (vec.keep (by decide : 256≤257) (ue.mono (by decide)))
  obtain ⟨arg,fg,amt⟩ := add_path MV.widthArg 252 139 f
  let g := f.update 154 (f 252+f 139)
  have ug : SameOutside costRegs u g :=
    (((ue.mono (by decide : E⊆costRegs)).trans (fe.mono (by decide))).trans (fg.mono (by decide)))
  let J := changeWrites ∪ widthWrites ∪ {252} ∪ insert 139 (locals 67) ∪ {154}
  have ag : SameOutside J a g := (fb.mono (by decide : changeWrites⊆J)).trans
    ((fc.mono (by decide : widthWrites⊆J)).trans ((fd.mono (by decide : {(252 : ℕ)}⊆J)).trans
      ((fe.mono (by decide : insert (139 : ℕ) (locals 67)⊆J)).trans (fg.mono (by decide)))))
  have argVal : g MV.widthArg.val=(widthArg B s.out : ℤ) := by
    change g 154=_; change g 154=f 252+f 139 at amt
    change e 252=c 252+c 152 at subtotal
    change f 139=(zwidth t.out : ℤ) at sizeZ
    have ct : c 152=(C5.width (FasterSVP.GDD26.intMatrixRat s.out) : ℤ) := cw
    rw [amt,fe _ (by decide : 252∉insert (139 : ℕ) (locals 67)),subtotal,fc _ (by decide : 252∉widthWrites),base,ct,sizeZ]
    simp [widthArg,C,t]
  have lg : Literals g := ⟨(ug _ (by decide)).trans h.lit.1,(ug _ (by decide)).trans h.lit.2.1,(ug _ (by decide)).trans h.lit.2.2⟩
  obtain ⟨v,pay,fh,done⟩ := charge_path g _ _ _ argVal (sum.keep ag (by decide) (by decide)) lg
  have wmat := dense_width_count _ mat lb
  have wvec := coeffWidth_count 146 139 sp t.out e (by decide) (by decide) (by decide) (by decide)
    litE ((ue _ (by decide)).trans h.dim) ((ue _ (by decide)).trans zp) (vec.keep (by decide : 256≤257) (ue.mono (by decide)))
  have cj := Executed.straight_bound join (k := 5) (by rfl)
  have cm := Executed.straight_bound pay (k := 11) (by rfl)
  change Physical (op (.add 252 252 152)) c e at acc
  change Physical (op (.add MV.widthArg 252 139)) f g at arg
  have emit := pay.seq (Physical.skip _)
  have av := arg.seq emit
  have zv := zw.seq av
  have sub := acc.seq zv
  have mw := wU.seq sub
  have total := prep.seq mw
  change Executed.count (.seq joinCost (.seq (.seq (block changeOps) (.seq basisWidth (.seq (op (.add 252 252 152)) (.seq (coeffWidth 146 139) (.seq (op (.add MV.widthArg 252 139)) (.seq charge .skip)))))) .skip)) u ≤ _
  rw [Executed.seq join (total.seq (Physical.skip _)),Executed.seq total (Physical.skip _),Executed.skip]
  rw [Executed.seq prep mw,Executed.seq wU sub,Executed.seq acc zv,Executed.seq zw av,
    Executed.seq arg emit,Executed.seq pay (Physical.skip _),Executed.skip,
    Executed.block changeOps a (by simp [changeOps,Named.Op.lower]),Executed.atom _ c (by simp [Named.Op.lower]),
    Executed.atom _ f (by simp [Named.Op.lower])]
  change _+(7+(_+(1+(_+(1+(_+0)))))+0) ≤ _
  change Executed.count (coeffWidth 146 139) e ≤ SlideMemory.vectorFee d (zwidth z) at wvec
  change Executed.count basisWidth b ≤ SlideMemory.matrixFee d d (width (SlideWire.changeGrid s.out)) at wmat
  omega

/-- The mapped-SVP arithmetic debit funds both physical width measurements,
the ledger merge, and the fee computation. This debit is disjoint from the
input-dependent extra used by the two copies and the integer transport. -/
theorem meters_funded {m d} (B : Mat m d) (s : Run (Change d)) {fp up desc n u}
    (high : 257<fp) (hu : 257<up) (h : Selection B s fp up desc n u) :
    Executed.count (seqs [joinCost,measure]) u ≤ arithmeticFee (widthArg B s.out) := by
  let U := SlideWire.changeGrid s.out
  let z := (svpPrepared (applyChange B s.out)).out
  let W := widthArg B s.out+2
  have mat := SlideMemory.meter_polynomial (.matrix 0 0 0 0 U)
  have vec := SlideMemory.meter_polynomial (.vector 0 0 0 z)
  change (3+(9+(1+(SlideMemory.matrixFee d d (width U)+(3+0)))))+10 ≤ 100*(width U+2)^3 at mat
  change (3+(3+(3+(SlideMemory.vectorFee d (zwidth z)+(3+0)))))+10 ≤ 100*(zwidth z+2)^3 at vec
  have um : width U+2 ≤ W := by dsimp [W,widthArg,U]; rw [change_width]; omega
  have zm : zwidth z+2 ≤ W := by dsimp [W,widthArg,z]; omega
  have mcost := mat.trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left um 3))
  have vcost := vec.trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left zm 3))
  have cost : Executed.count (seqs [joinCost,measure]) u ≤
      25+SlideMemory.matrixFee d d (width U)+SlideMemory.vectorFee d (zwidth z) := meters_count B s high hu h
  have base : 2 ≤ W := by dsimp [W]; omega
  have coeff := Nat.pow_le_pow_left base 5
  have ample : 200*W^3 ≤ 64*W^8 := by
    calc _ ≤ (64*W^5)*W^3 := Nat.mul_le_mul_right _ (by norm_num at coeff; omega)
         _ = _ := by ring
  change _ ≤ 64*W^8
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
