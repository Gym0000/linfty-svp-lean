import LinftySVP.Layered.Impl.ReduceBasis.MVRankLayer

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def capture : Ops := [mov facets saved,mov count Enum.length]
theorem model_next {m d} (B : Mat m d) (r : ℕ) (more : r<d) :
    let P := prefixResult B r ((Nat.le_succ r).trans more)
    let C := subbasis B (r+1) more
    let L := C5.representatives C P.out
    let F := C5.filterFacets C L.out
    prefixResult B (r+1) more=⟨F.out,P.localOps+L.localOps+F.localOps,P.calls++L.calls++F.calls,max (max P.peak L.peak) F.peak⟩ := by
  intro P C L F
  simp [prefixResult,C5.rankFacets,Bind.bind,P,C,L,F,previous,List.append_assoc,Nat.add_assoc,max_assoc]

theorem next_path (filter : Filter.BodyCorrect) {m d B p r dim v} (h : @Frame m d B p r dim v) (more : r<d) (ops pk : ℕ)
    (cash : Ledger v (ops+(prefixResult B r dim).localOps) (max pk (prefixResult B r dim).peak)) :
    ∃ u, Physical next v u ∧ SameOutside (stepArea p m d) v u ∧ Frame B p (r+1) more u ∧
      Ledger u (ops+(prefixResult B (r+1) more).localOps) (max pk (prefixResult B (r+1) more).peak) := by
  let C := subbasis B (r+1) more
  let V := (prefixResult B r dim).out
  let L := C5.representatives C V
  let F := C5.filterFacets C L.out
  let q := r+1
  let sv := savedAt p m d
  let w := workAt p m d
  let cp := Layer.scratch w m q (2^q)
  let a := cp+L.out.length*q
  let hi := Filter.endAt a q (2*L.out.length)
  let D := stepArea p m d
  have sh : 257< sv := by have := h.raw.high; dsimp [sv,savedAt]; omega
  have sw : sv≤w := Nat.le_add_right ..
  have wc : w≤cp := by dsimp [cp,Layer.scratch]; omega
  have ca : cp≤a := Nat.le_add_right ..
  have room := (heap_bounds (p := p) (m := m) (r := r+1) more (representatives_size C V)).2
  obtain ⟨e,layer,ve,input,arenaE,bill,saveE,remE,workE⟩ := layer_path h more _ _ cash
  obtain ⟨f,src,filterRun,ef,srcLow,srcEnd,ansP,ansN,vals,paid⟩ := filter C L.out e input arenaE _ _ bill
  have cover : Filter.writeArea a q (2*L.out.length)⊆D := Finset.union_subset_union (by decide : Filter.mutable⊆stepRegs)
    (Finset.Ico_subset_Ico (sw.trans (wc.trans ca)) room)
  have regs := registersBelow ef (by change 256≤a; omega)
  let g := evalBlock capture f
  let K : Finset ℕ := {166,167}
  obtain ⟨grab, fg⟩ := Physical.blockFrame capture f K
  have fsv : f 241=(sv : ℤ) := (regs saved (by decide)).trans saveE
  have zf : f 44=0 := (regs 44 (by decide)).trans input.lit.1
  have nF : f 199=(F.out.length : ℤ) := ansN
  have data : g facets.val=(sv : ℤ) ∧ g count.val=(F.out.length : ℤ) := by
    simp [g,capture,facets,count,saved,Enum.length,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,fsv,nF,zf]
  have head : a≤ src := srcLow
  have stage := vals.keep fg (by intro j hit; have lo := (Finset.mem_Ico.mp hit).1; simp [K]; omega)
  have len : F.out.length≤2*(2^q) := (Filter.filter_size C L.out).trans (Nat.mul_le_mul_left _ (representatives_size C V))
  have cap : sv+F.out.length*q≤w := by
    have pow : 2^q≤(2 : ℕ)^d := Nat.pow_le_pow_right (by decide) more
    have v : F.out.length*q≤2*2^d*d := Nat.mul_le_mul (len.trans (Nat.mul_le_mul_left _ pow)) more
    dsimp [w,workAt,sv]; omega
  have dimG := (fg _ (by decide)).trans ((regs rank (by decide)).trans input.basis.columns)
  have litG : Literals g := ⟨(fg _ (by decide)).trans zf,(fg _ (by decide)).trans ((regs 45 (by decide)).trans input.lit.2.1),
    (fg _ (by decide)).trans ((regs 46 (by decide)).trans input.lit.2.2)⟩
  obtain ⟨b,copy,gb,buf⟩ := copy_path (src := src) (dst := sv) (d := q) F.out g (by omega) sh (cap.trans (wc.trans (ca.trans head))) stage ((fg _ (by decide)).trans ansP)
    data.1 dimG data.2 litG
  have copysub : copyRegs∪words sv (F.out.length*q)⊆D := Finset.union_subset_union (by decide : copyRegs⊆stepRegs)
    (Finset.Ico_subset_Ico le_rfl (cap.trans (work_le_limit p m d)))
  have rg := registersBelow gb (by omega)
  let u := b.update 243 (b 243-b 45)
  obtain ⟨tick, bu⟩ := Physical.atomFrame (dec remaining) b 243
  have vf := ve.trans (ef.mono cover)
  have full := ((vf.trans (fg.mono ((show K⊆stepRegs by decide).trans Finset.subset_union_left))).trans (gb.mono copysub)).trans
    (bu.mono ((show ({243} : Finset ℕ)⊆stepRegs by decide).trans Finset.subset_union_left))
  have small (i : R) (free : i.val∉copyRegs) (k : i.val∉K) (t : i.val≠243) := (bu i.val (by simpa using t)).trans ((rg i free).trans (fg i.val k))
  have litU : Literals u := ⟨(small 44 (by decide) (by decide) (by decide)).trans zf,
    (small 45 (by decide) (by decide) (by decide)).trans ((regs 45 (by decide)).trans input.lit.2.1),
    (small 46 (by decide) (by decide) (by decide)).trans ((regs 46 (by decide)).trans input.lit.2.2)⟩
  have leftB : b 243=((d-r : ℕ) : ℤ) := (rg remaining (by decide)).trans ((fg _ (by decide)).trans ((regs remaining (by decide)).trans remE))
  have oneB : b 45=1 := (rg 45 (by decide)).trans litG.2.1
  have tail := Physical.append (xs := beginParts++[block filterSetup]) (ys := [Filter.body,block capture,copyBody,op (dec remaining)])
    layer (filterRun.seq (grab.seq (copy.seq (tick.seq (Physical.skip _)))))
  have endData : Frame B p (r+1) more u := by
    refine ⟨h.raw.keep full,(small rows (by decide) (by decide) (by decide)).trans ((regs rows (by decide)).trans input.basis.height),
      (bu _ (by decide)).trans ((rg rank (by decide)).trans dimG),
      (small stride (by decide) (by decide) (by decide)).trans ((regs stride (by decide)).trans input.basis.pitch),
      (small basis (by decide) (by decide) (by decide)).trans ((regs basis (by decide)).trans input.basis.first),
      (small saved (by decide) (by decide) (by decide)).trans fsv,
      (small work (by decide) (by decide) (by decide)).trans ((regs work (by decide)).trans workE),?_,
      (bu _ (by decide)).trans ((rg facets (by decide)).trans data.1),?_,?_,litU⟩
    · simp [u,remaining,Finsupp.update_apply,leftB,oneB]; omega
    · exact (bu _ (by decide)).trans ((rg count (by decide)).trans data.2)
    · exact buf.keep bu (by intro j hit; have lo := (Finset.mem_Ico.mp hit).1; change sv≤j at lo; simp; omega)
  have late := Ledger.mk ((small ledger (by decide) (by decide) (by decide)).trans paid.1) ((small peak (by decide) (by decide) (by decide)).trans paid.2)
  exact ⟨_,tail,full,endData,by rw [model_next B r more]; simpa only [Nat.add_assoc,max_assoc] using late⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
