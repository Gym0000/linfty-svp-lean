import LinftySVP.Layered.Impl.ReduceBasis.SlideMeterFrameFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

def Meter.timeBound : Meter → ℕ
  | @Meter.matrix m d _ _ _ _ A => (3+(9+(1+(matrixFee m d (width A)+(3+0)))))+10
  | @Meter.vector d _ _ _ z => (3+(3+(3+(vectorFee d (zwidth z)+(3+0)))))+10

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· slide_read_sources); (· intro i h; simp [meterWrites,fieldWrites] at *; tauto)))
private theorem meterPaid (x : Meter) (fp n : ℕ) (hf : 257<fp) (hx : x.high) :
    PaidRule x.text (meterWrites fp) (field fp 50 n :: x.args fp) [field fp 50 (n+x.amount)] x.timeBound := by
  cases x with
  | matrix ms ds ps p A =>
    apply startPaid
    stp advancePaid (paidMatrixFrame A fp ms ds ps 49 p hf hx)
    apply SlideInstall.keepPaid (SlideStraightCost.paid (addField fp 50 50 49 n (width A) hf) (show SlideStraightCost.price (SlideWorkspace.addSlot 50 50 49)=some 10 from rfl))
      (by intro i h; simp [meterWrites,fieldWrites] at *; tauto) _ (fun _ _ _ _ h => h)
    intro u seen; apply Journal.read seen
    slide_meter_reads
  | vector ds ps p z =>
    apply startPaid
    stp advancePaid (paidVectorFrame z fp ds ps 49 p hf hx)
    apply SlideInstall.keepPaid (SlideStraightCost.paid (addField fp 50 50 49 n (zwidth z) hf) (show SlideStraightCost.price (SlideWorkspace.addSlot 50 50 49)=some 10 from rfl))
      (by intro i h; simp [meterWrites,fieldWrites] at *; tauto) _ (fun _ _ _ _ h => h)
    intro u seen; apply Journal.read seen
    slide_meter_reads

private theorem metersPaid (xs : List Meter) (fp n : ℕ) (hf : 257<fp)
    (hi : ∀ x∈xs, x.high) (room : Safe (meterWrites fp) (xs.flatMap (Meter.args fp))) :
    PaidRule (seqs (xs.map Meter.text)) (meterWrites fp)
      (field fp 50 n::xs.flatMap (Meter.args fp)) [field fp 50 (n+(xs.map Meter.amount).sum)] (xs.map Meter.timeBound).sum := by
  induction xs generalizing n with
  | nil => exact SlideStraightCost.paid (SlideSwitch.skip (meterWrites fp) (Known [field fp 50 n])) rfl
  | cons x xs ih =>
    let tail := xs.flatMap (Meter.args fp)
    have keep : Safe (meterWrites fp) tail := fun a ha => room a (List.mem_append_right _ ha)
    have head := meterPaid x fp n hf (hi x (by simp))
    let Q := Known (field fp 50 (n+x.amount)::tail)
    have first := SlideInstall.keepPaid head (E := meterWrites fp) (P' := Known (field fp 50 n::(x.args fp++tail))) (Q' := Q)
      (fun _ => id) (fun u h => ⟨h.1,((known_append _ _ _).mp h.2).1⟩)
      (fun u v h fr got => ⟨got.1,transport keep fr ((known_append _ _ _).mp h.2).2⟩)
    simpa only [PaidRule,seqs,List.foldr_cons,List.map_cons,List.sum_cons,List.flatMap_cons,tail,←Nat.add_assoc] using
      first.seq (ih (n+x.amount) (fun y hy => hi y (by simp [hy])) keep)

theorem paidFee (xs : List Meter) (fp old pk : ℕ) (hf : 257<fp)
    (hi : ∀ x∈xs, x.high) (room : Safe (meterWrites fp) (xs.flatMap (Meter.args fp))) :
    let n := (xs.map Meter.amount).sum
    PaidRule (SlideCalls.fee (xs.map Meter.text)) (feeWrites fp)
      ([reg 3 fp,field fp 12 old,field fp 13 pk] ++ xs.flatMap (Meter.args fp))
      [field fp 12 (old+arithmeticFee n),field fp 13 (max pk n)] (4+((xs.map Meter.timeBound).sum+29)) := by
  intro n
  let data := xs.flatMap (Meter.args fp)
  let ctrl := [reg 3 fp,field fp 12 old,field fp 13 pk]
  have park : Safe (meterWrites fp) ctrl := by
    simp [ctrl,meterWrites,reg,field,SlideDescriptors.bank]; omega
  let P := Known (ctrl++data)
  let Q (u : Memory) := P u ∧ (field fp 50 0).Holds u
  let R (u : Memory) := Known ctrl u ∧ (field fp 50 n).Holds u
  have startSub : fieldWrites fp 50 ⊆ meterWrites fp := by intro i h; simp [fieldWrites,meterWrites] at *; tauto
  have set := SlideStraightCost.paid (setField fp 50 0 hf) (show SlideStraightCost.price (SlideWorkspace.set 50 0)=some 4 from rfl)
  have start : Paid (SlideWorkspace.set 50 0) (feeWrites fp) P Q 4 := by
    apply SlideInstall.keepPaid set (startSub.trans Finset.subset_union_left)
      (fun u h => ⟨((known_append ctrl data u).mp h).1.1,trivial⟩)
    intro u v src fr result
    obtain ⟨c,d⟩ := (known_append _ _ _).mp src
    exact ⟨(known_append _ _ _).mpr ⟨transport park (fr.mono startSub) c,transport room (fr.mono startSub) d⟩,result.1⟩
  have total := metersPaid xs fp 0 hf hi room
  have counted : Paid (seqs (xs.map Meter.text)) (feeWrites fp) Q R (xs.map Meter.timeBound).sum := by
    apply SlideInstall.keepPaid total Finset.subset_union_left (fun u h => ⟨h.2,((known_append _ _ _).mp h.1).2⟩)
    intro u v h fr out
    exact ⟨transport park fr ((known_append _ _ _).mp h.1).1,by simpa [n] using out.1⟩
  apply start.seq
  apply counted.seq
  apply SlideInstall.keepPaid (SlideStraightCost.paid (frameCharge fp n old pk hf) (show SlideStraightCost.price (SlideWorkspace.charge 50 12 13)=some 29 from rfl))
    (by intro i h; simp [ledgerWrites,feeWrites,meterWrites] at *; tauto) _ (fun _ _ _ _ x => x)
  intro u h
  exact ⟨h.1.1,h.2,h.1.2⟩

theorem feeUniform (xs : List Meter) (fp old pk : ℕ) (hf : 257<fp)
    (hi : ∀ x∈xs, x.high) (room : Safe (meterWrites fp) (xs.flatMap (Meter.args fp))) :
    let n := (xs.map Meter.amount).sum
    Rule (SlideCalls.fee (xs.map Meter.text)) (feeWrites fp)
      ([reg 3 fp,field fp 12 old,field fp 13 pk] ++ xs.flatMap (Meter.args fp))
      [field fp 12 (old+arithmeticFee n),field fp 13 (max pk n)] := (paidFee xs fp old pk hf hi room).fragment

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
