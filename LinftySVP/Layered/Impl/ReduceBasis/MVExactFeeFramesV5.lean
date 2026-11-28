import LinftySVP.Layered.Impl.ReduceBasis.MVExactScalarBankV5

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

def parentTermArgs (fp : ℕ) : Meter → List Slice
  | @Meter.matrix m d ms ds ps p A => [reg 14 fp,field fp ms m,field fp ds d,field fp ps p,SlideMemory.basis p A]
  | @Meter.vector d ds ps p z => [reg 14 fp,field fp ds d,field fp ps p,coeff p z]

def termWrites (fp : ℕ) := numericalBank ∪ {fp+49,fp+50}
def ledgerChanges (fp : ℕ) := numericalBank ∪ {fp+12,fp+13}
def parentFeeWrites (fp : ℕ) := termWrites fp ∪ ledgerChanges fp

local macro "fee_bounds" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [termWrites,ledgerChanges,numericalBank,RegisterBounds.holes,
    widthWrites,Face.bankArea,literalWrites,show ctl=256 from rfl] at * <;> omega))
local macro "fee_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> fee_bounds))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advance $t; (· fee_reads); (· intro i h; fee_bounds)))
theorem charge_parent (fp n old pk : ℕ) (hf : 257<fp) :
    PaidRule (code (SlideWorkspace.charge 50 12 13)) (ledgerChanges fp)
      [reg 14 fp,field fp 50 n,field fp 12 old,field fp 13 pk]
      [field fp 12 (old+arithmeticFee n),field fp 13 (max pk n)] 29 := by
  apply SlideStraightCost.paid (ok := rfl)
  change Rule (seqs [MV.constants,readParent 50 154,readParent 12 216,readParent 13 217,
    code MV.charge,writeParent 12 216,writeParent 13 217]) _ _ _
  apply beginRule
  apply advance setRegs
  · slide_read_sources
  · intro i h; fee_bounds
  adv (read_parent fp 50 n 154 hf)
  adv (read_parent fp 12 old 216 hf)
  adv (read_parent fp 13 pk 217 hf)
  apply advance (uniformPaid (raw_charge_bank n old pk))
  · unfold literals; fee_reads
  · exact Finset.subset_union_left
  adv (write_parent fp 12 (old+arithmeticFee n) 216 (by decide))
  adv (write_parent fp 13 (max pk n) 217 (by decide))
  exact finishRule (by fee_reads)

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply advancePaid $t; (· unfold parentTermArgs; fee_reads); (· intro i h; fee_bounds)))
theorem term_parent (x : Meter) (fp n : ℕ) (hf : 257<fp) (hx : x.high) :
    PaidRule (code x.text) (termWrites fp) (field fp 50 n :: parentTermArgs fp x)
      [field fp 50 (n+x.amount)] x.timeBound := by
  cases x with
  | matrix ms ds ps p A =>
    apply startPaid
    adv₂ (width_parent A fp ms ds ps 49 p hf hx)
    apply SlideInstall.keepPaid (SlideStraightCost.paid (add_parent fp 50 50 49 n (width A) hf) (show _=some 10 from rfl))
      (by intro i h; fee_bounds) _ (fun _ _ _ _ h => h)
    intro u seen; apply Journal.read seen
    unfold parentTermArgs; fee_reads
  | vector ds ps p z =>
    apply startPaid
    adv₂ (vector_parent z fp ds ps 49 p hf hx)
    apply SlideInstall.keepPaid (SlideStraightCost.paid (add_parent fp 50 50 49 n (zwidth z) hf) (show _=some 10 from rfl))
      (by intro i h; fee_bounds) _ (fun _ _ _ _ h => h)
    intro u seen; apply Journal.read seen
    unfold parentTermArgs; fee_reads

theorem terms_parent (xs : List Meter) (fp n : ℕ) (hf : 257<fp) (hi : ∀ x∈xs, x.high)
    (room : Safe (termWrites fp) (xs.flatMap (parentTermArgs fp))) :
    PaidRule (code (seqs (xs.map Meter.text))) (termWrites fp) (field fp 50 n::xs.flatMap (parentTermArgs fp))
      [field fp 50 (n+(xs.map Meter.amount).sum)] (xs.map Meter.timeBound).sum := by
  induction xs generalizing n with
  | nil => exact SlideStraightCost.paid (SlideSwitch.skip (termWrites fp) (Known [field fp 50 n])) rfl
  | cons x xs ih =>
    let rest := xs.flatMap (parentTermArgs fp)
    have kept : Safe (termWrites fp) rest := fun a ha => room a (List.mem_append_right _ ha)
    have f := term_parent x fp n hf (hi x (by simp))
    let Q := Known (field fp 50 (n+x.amount)::rest)
    have first := SlideInstall.keepPaid f (E := termWrites fp) (P' := Known (field fp 50 n::(parentTermArgs fp x++rest))) (Q' := Q)
      (fun _ => id) (fun _ h => ⟨h.1,((known_append _ _ _).mp h.2).1⟩)
      (fun u v h fr out => ⟨out.1,transport kept fr ((known_append _ _ _).mp h.2).2⟩)
    have mapSeq (a b : Text) : code (.seq a b)=.seq (code a) (code b) := rfl
    simpa only [PaidRule,seqs,mapSeq,List.foldr_cons,List.map_cons,List.sum_cons,List.flatMap_cons,rest,←Nat.add_assoc]
      using first.seq (ih (n+x.amount) (fun y hy => hi y (by simp [hy])) kept)

/-- The same list rule runs both actual fee instructions of the conditioner
and records their arithmetic fees and peaks in the parent header. -/
theorem fee_parent (xs : List Meter) (fp old pk : ℕ) (hf : 257<fp) (hi : ∀ x∈xs, x.high)
    (safe : Safe (termWrites fp) (xs.flatMap (parentTermArgs fp))) :
    let n := (xs.map Meter.amount).sum
    PaidRule (code (SlideCalls.fee (xs.map Meter.text))) (parentFeeWrites fp)
      ([reg 14 fp,field fp 12 old,field fp 13 pk]++xs.flatMap (parentTermArgs fp))
      [field fp 12 (old+arithmeticFee n),field fp 13 (max pk n)] (4+((xs.map Meter.timeBound).sum+29)) := by
  intro n
  let data := xs.flatMap (parentTermArgs fp)
  let controls := [reg 14 fp,field fp 12 old,field fp 13 pk]
  have park : Safe (termWrites fp) controls := by
    simp only [controls,safe_cons,safe_nil,and_true,reg,field,park_scalar]
    fee_bounds
  let P := Known (controls++data)
  let Q (u : Memory) := P u ∧ (field fp 50 0).Holds u
  let T (u : Memory) := Known controls u ∧ (field fp 50 n).Holds u
  have sub : ({152,155,fp+50}:Finset ℕ) ⊆ termWrites fp := by intro i h; fee_bounds
  have first : Paid (code (SlideWorkspace.set 50 0)) (parentFeeWrites fp) P Q 4 := by
    apply SlideInstall.keepPaid (SlideStraightCost.paid (set_parent fp 50 0) (show _=some 4 from rfl))
      (sub.trans Finset.subset_union_left) (fun u h => ⟨((known_append controls data u).mp h).1.1,trivial⟩)
    intro u v pre fr out
    obtain ⟨c,d⟩ := (known_append _ _ _).mp pre
    exact ⟨(known_append _ _ _).mpr ⟨transport park (fr.mono sub) c,transport safe (fr.mono sub) d⟩,out.1⟩
  have total := terms_parent xs fp 0 hf hi safe
  have mid : Paid (code (seqs (xs.map Meter.text))) (parentFeeWrites fp) Q T (xs.map Meter.timeBound).sum := by
    apply SlideInstall.keepPaid total Finset.subset_union_left (fun u h => ⟨h.2,((known_append _ _ _).mp h.1).2⟩)
    intro u v h fr out
    exact ⟨transport park fr ((known_append _ _ _).mp h.1).1,by simpa [n] using out.1⟩
  apply first.seq (mid.seq ?_)
  apply SlideInstall.keepPaid (charge_parent fp n old pk hf) Finset.subset_union_right _ (fun _ _ _ _ h => h)
  intro _ h
  exact ⟨h.1.1,h.2,h.1.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
