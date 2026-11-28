import LinftySVP.Layered.Impl.ReduceBasis.MVMappedMeters

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
open Algorithm Structured Kit ArrayKernel C5
set_option maxRecDepth 12000

def measureRegs : Finset ℕ := changeWrites ∪ widthWrites ∪ {252} ∪ insert 139 (locals 67) ∪ {154} ∪ billWrites
def costRegs := joinWrites ∪ measureRegs

private theorem add_path (r i j : R) (u : Memory) :
    let v := u.update r.val (u i.val+u j.val)
    Physical (op (.add r i j)) u v ∧ SameOutside {r.val} u v ∧ v r.val=u i.val+u j.val :=
  ⟨by simpa [op,Named.Op.lower,bank,Op.eval] using
      Physical.instruction (.add r i j) u (by simp [Named.Op.lower]),
    SameOutside.update_singleton u r.val _,by simp⟩

structure Charged {m d} (B : Mat m d) (s : Run (Change d)) (fp up desc n : ℕ) (v : Memory) : Prop where
  saved : Saved B s fp up desc n v
  selected : ∃ sp : ℕ, v 146=(sp : ℤ) ∧ CoeffAt v sp (svpPrepared (applyChange B s.out)).out
  dim : v 161=(d : ℤ)
  matrix : v 164=(up : ℤ)
  lit : Literals v
  cash : Ledger v (mappedSVP B s).localOps (mappedSVP B s).peak

theorem costs_path {m d} (B : Mat m d) (s : Run (Change d)) {fp up desc n u}
    (high : 257<fp) (hu : 257<up) (h : Selection B s fp up desc n u) :
    ∃ v, Physical (seqs [joinCost,measure]) u v ∧ SameOutside costRegs u v ∧ Charged B s fp up desc n v := by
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
  have uv : SameOutside costRegs u v := ug.trans (fh.mono (by decide))
  have ptr : v 164=(up : ℤ) := (fh 164 (by decide)).trans ((fg 164 (by decide)).trans
    ((fe 164 (by decide)).trans ((fd 164 (by decide)).trans ((fc 164 (by decide)).trans mat.first))))
  refine ⟨v,join.seq ((prep.seq (wU.seq (acc.seq (zw.seq (arg.seq (pay.seq (Physical.skip _))))))).seq (Physical.skip _)),
    uv,save uv (by rfl) h.saved,⟨sp,(uv _ (by decide)).trans zp,vec.keep (by decide : 256≤257) (uv.mono (by decide))⟩,
    (uv _ (by decide)).trans h.dim,ptr,⟨(uv _ (by decide)).trans h.lit.1,(uv _ (by decide)).trans h.lit.2.1,
      (uv _ (by decide)).trans h.lit.2.2⟩,?_⟩
  simpa only [fields,C,t] using done

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
