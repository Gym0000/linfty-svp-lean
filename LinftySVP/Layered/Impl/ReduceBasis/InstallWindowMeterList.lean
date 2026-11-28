import LinftySVP.Layered.Impl.ReduceBasis.ShortPageLedger

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Known reg field Meter Safe Journal meterWrites feeWrites fieldWrites)

/-- Every entry of a meter carries both the physical extent and the
actual word widths. Unspecified scratch is never part of this predicate. -/
def MeterFits (w : Window) (fp : ℕ) : Meter → Prop
  | .matrix (m := m) (d := d) ms ds ps p B =>
      257 < p ∧ fp+ms < w.hi ∧ fp+ds < w.hi ∧ fp+ps < w.hi ∧
      m < w.hi ∧ d < w.hi ∧ p < w.hi ∧ p+2*(m*d) ≤ w.hi ∧
      (width B).size ≤ (w.env 0).width ∧ ∀ i j, Rational.Width (B i j) (w.env 0).width
  | .vector (d := d) ds ps p z =>
      257 < p ∧ fp+ds < w.hi ∧ fp+ps < w.hi ∧ d < w.hi ∧ p < w.hi ∧ p+d ≤ w.hi ∧
      (zwidth z).size ≤ (w.env 0).width ∧ ∀ i, bits (z i) ≤ (w.env 0).width

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· slide_meter_reads); (· intro i h; simp only [meterWrites,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at h ⊢; omega)))
theorem meterTermP (w : Window) (x : Meter) (fp n : ℕ) (hf : 257 < fp) (frame : fp+50 < w.hi)
    (fit : MeterFits w fp x) (wide : (n+x.amount).size ≤ (w.env 0).width) :
    Top.PRule w x.text (meterWrites fp) (field fp 50 n::x.args fp)
      [field fp 50 (n+x.amount)] x.timeBound := by
  cases x with
  | matrix ms ds ps p B =>
    obtain ⟨hp,sm,sd,sp,hm,hd,pHi,last,wb,words⟩ := fit
    apply Top.beginP
    apply Top.advanceP (matrixMeterP w B fp ms ds ps 49 p hf hp hm hd pHi sm sd sp (by omega) last wb words)
    · slide_read_sources
    · intro i h; simp only [meterWrites,fieldWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at h ⊢
      exact h.elim (fun e => Or.inr (Or.inl e)) Or.inl
    stp Top.lastP (addFieldWordsP w fp 50 50 49 n (width B) hf frame (by omega) frame wide)
    · slide_meter_reads
  | vector ds ps p z =>
    obtain ⟨hp,sd,sp,hd,pHi,last,wb,words⟩ := fit
    apply Top.beginP
    apply Top.advanceP (vectorMeterP w z fp ds ps 49 p hf hp hd pHi sd sp (by omega) last wb words)
    · slide_read_sources
    · intro i h; simp only [meterWrites,fieldWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at h ⊢
      exact h.elim (fun e => Or.inr (Or.inl e)) Or.inl
    stp Top.lastP (addFieldWordsP w fp 50 50 49 n (zwidth z) hf frame (by omega) frame wide)
    · slide_meter_reads

theorem meterListP (w : Window) (xs : List Meter) (fp n : ℕ) (hf : 257 < fp) (frame : fp+50 < w.hi)
    (fit : ∀ x∈xs, MeterFits w fp x) (room : Safe (meterWrites fp) (xs.flatMap (Meter.args fp)))
    (wide : (n+(xs.map Meter.amount).sum).size ≤ (w.env 0).width) :
    Top.PRule w (seqs (xs.map Meter.text)) (meterWrites fp)
      (field fp 50 n::xs.flatMap (Meter.args fp)) [field fp 50 (n+(xs.map Meter.amount).sum)]
      (xs.map Meter.timeBound).sum := by
  induction xs generalizing n with
  | nil =>
    intro u h
    exact ⟨u,0,Steps.skip w u,le_rfl,SameOutside.refl _ _,by simpa using h⟩
  | cons x xs ih =>
    let tail := xs.flatMap (Meter.args fp)
    have keep : Safe (meterWrites fp) tail := fun a ha => room a (List.mem_append_right _ ha)
    have head := meterTermP w x fp n hf frame (fit x (by simp))
      ((Nat.size_le_size (show n+x.amount ≤ n+((x::xs).map Meter.amount).sum by simp)).trans wide)
    let Q := Known (field fp 50 (n+x.amount)::tail)
    have first := head.weaken (P' := Known (field fp 50 n::(x.args fp++tail))) (Q' := Q)
      (fun u h => ⟨h.1,((SlideMemory.known_append _ _ _).mp h.2).1⟩)
      (fun u v h fr got => ⟨got.1,SlideMemory.transport keep fr ((SlideMemory.known_append _ _ _).mp h.2).2⟩)
      (fun _ => id) le_rfl
    have last := ih (n+x.amount) (fun y hy => fit y (by simp [hy])) keep
      (by simpa [List.map_cons,List.sum_cons,Nat.add_assoc] using wide)
    simpa only [Top.PRule,seqs,List.foldr_cons,List.map_cons,List.sum_cons,List.flatMap_cons,tail,←Nat.add_assoc]
      using first.seq last

theorem _root_.LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage.meterFeeP (w : Window) (xs : List Meter) (fp old pk : ℕ) (hf : 257 < fp) (frame : fp+50 < w.hi)
    (fit : ∀ x∈xs, MeterFits w fp x) (room : Safe (meterWrites fp) (xs.flatMap (Meter.args fp)))
    (wide : ((xs.map Meter.amount).sum).size ≤ (w.env 0).width)
    (peakWidth : pk.size ≤ (w.env 0).width)
    (feeWidth : (old+arithmeticFee (xs.map Meter.amount).sum).size ≤ (w.env 0).width) :
    Top.PRule w (SlideCalls.fee (xs.map Meter.text)) (feeWrites fp)
      ([reg 3 fp,field fp 12 old,field fp 13 pk]++xs.flatMap (Meter.args fp))
      [field fp 12 (old+arithmeticFee (xs.map Meter.amount).sum),field fp 13 (max pk (xs.map Meter.amount).sum)]
      (4+((xs.map Meter.timeBound).sum+29)) := by
  let data := xs.flatMap (Meter.args fp)
  let ctrl := [reg 3 fp,field fp 12 old,field fp 13 pk]
  let P := Known (ctrl++data)
  let Q (u : Memory) := P u ∧ (field fp 50 0).Holds u
  let R (u : Memory) := Known ctrl u ∧ (field fp 50 (xs.map Meter.amount).sum).Holds u
  have park : Safe (meterWrites fp) ctrl := by simp [ctrl,meterWrites,reg,field,SlideDescriptors.bank]; omega
  have startSub : ({152,155,fp+50} : Finset ℕ) ⊆ meterWrites fp := by
    intro i h; simp only [meterWrites,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at h ⊢; omega
  have start : Top.PFrag w (SlideWorkspace.set 50 0) (feeWrites fp) P Q 4 := by
    apply (Top.setP w fp 50 0 hf frame (by omega)).weaken
      (fun u h => ⟨((SlideMemory.known_append ctrl data u).mp h).1.1,trivial⟩) _
      (startSub.trans Finset.subset_union_left) le_rfl
    intro u v h fr out
    obtain ⟨c,d⟩ := (SlideMemory.known_append _ _ _).mp h
    exact ⟨(SlideMemory.known_append _ _ _).mpr
      ⟨SlideMemory.transport park (fr.mono startSub) c,SlideMemory.transport room (fr.mono startSub) d⟩,out.1⟩
  have total := meterListP w xs fp 0 hf frame fit room (by simpa using wide)
  have counted : Top.PFrag w (seqs (xs.map Meter.text)) (feeWrites fp) Q R (xs.map Meter.timeBound).sum := by
    apply total.weaken (fun u h => ⟨h.2,((SlideMemory.known_append _ _ _).mp h.1).2⟩) _
      Finset.subset_union_left le_rfl
    intro u v h fr out
    exact ⟨SlideMemory.transport park fr ((SlideMemory.known_append _ _ _).mp h.1).1,by simpa using out.1⟩
  apply start.seq
  apply counted.seq
  apply (ShortPage.chargeFrameP w fp _ old pk hf frame wide peakWidth feeWidth).weaken _ (fun _ _ _ _ h => h)
    (by intro i h; simp only [SlideMemory.ledgerWrites,feeWrites,meterWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at h ⊢
        exact h.elim (fun b => Or.inl (Or.inl b)) Or.inr) le_rfl
  intro u h
  exact ⟨h.1.1,h.2,h.1.2⟩

theorem meterFeeP (w : Window) (xs : List Meter) (fp : ℕ) (hf : 257 < fp) (frame : fp+50 < w.hi)
    (fit : ∀ x∈xs, MeterFits w fp x) (room : Safe (meterWrites fp) (xs.flatMap (Meter.args fp)))
    (wide : ((xs.map Meter.amount).sum).size ≤ (w.env 0).width)
    (feeWidth : (arithmeticFee (xs.map Meter.amount).sum).size ≤ (w.env 0).width) :
    Top.PRule w (SlideCalls.fee (xs.map Meter.text)) (feeWrites fp)
      ([reg 3 fp,field fp 12 0,field fp 13 0]++xs.flatMap (Meter.args fp))
      [field fp 12 (arithmeticFee (xs.map Meter.amount).sum),field fp 13 (xs.map Meter.amount).sum]
      (4+((xs.map Meter.timeBound).sum+29)) := by
  simpa only [Nat.zero_add,Nat.zero_max] using
    ShortPage.meterFeeP w xs fp 0 0 hf frame fit room wide (by simp) (by simpa using feeWidth)

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
