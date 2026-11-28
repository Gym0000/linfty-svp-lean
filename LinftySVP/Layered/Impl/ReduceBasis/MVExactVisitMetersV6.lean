import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueInputFront
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitDispatchV6
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageLedger

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

local macro "meter_bounds" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) [termWrites,ledgerChanges,numericalBank,RegisterBounds.holes,
    widthWrites,Face.bankArea,literalWrites,show ctl=256 from rfl] at * <;> omega))
local macro "meter_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> meter_bounds))

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· meter_reads); (· intro i h; meter_bounds)))
private theorem add_meter_slot (w : Window) (fp n v : ℕ) (hf : 257<fp) (room : fp+96≤w.hi)
    (word : (n+v).size≤(w.env 0).width) :
    Top.PRule w (code (SlideWorkspace.addSlot 50 50 49)) {152,153,155,fp+50}
      [reg 14 fp,field fp 50 n,field fp 49 v] [field fp 50 (n+v)] 10 := by
  have wn := (Nat.size_le_size (Nat.le_add_right n v)).trans word
  have wv := (Nat.size_le_size (Nat.le_add_left v n)).trans word
  change Top.PRule w (seqs [readParent 50 152,readParent 49 153,op (.add 152 152 153),writeParent 50 152]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(1+(3+0)))) ?_ (by decide)
  stp Top.advanceP (read_parent_in w fp 50 n 152 hf (by omega) (Kern.bits_nat wn))
  stp Top.advanceP (read_parent_in w fp 49 v 153 hf (by omega) (Kern.bits_nat wv))
  stp Top.advanceP (InstallWindow.addWordsP w 152 152 153 n v (by omega) wn wv)
  stp Top.advanceP (write_parent_in w fp 50 (n+v) 152 (by decide) hf (by omega) (Kern.bits_nat word))
  exact Top.finishP (by meter_reads)

def visitMeterFits (w : Window) : Meter → Prop
  | @Meter.matrix m d ms ds bs p A => ms<96 ∧ ds<96 ∧ bs<96 ∧ 257<p ∧ p<w.hi ∧
      p+2*(m*d)≤w.hi ∧ m<w.hi ∧ d<w.hi ∧ ∀ i j, Rational.Width (A i j) (w.env 0).width
  | .vector .. => False

set_option hygiene false in local macro "stp2 " t:term : tactic =>
  `(tactic| (apply $t; (· unfold parentTermArgs; meter_reads); (· intro i h; meter_bounds)))
private theorem line_meter_in (w : Window) (x : Meter) (fp n : ℕ) (hf : 257<fp)
    (slots : fp+96≤w.hi) (ok : visitMeterFits w x) (wn : (n+x.amount).size≤(w.env 0).width) :
    Top.PRule w (code x.text) (termWrites fp) (field fp 50 n::parentTermArgs fp x)
      [field fp 50 (n+x.amount)] x.timeBound := by
  cases x with
  | vector => contradiction
  | @matrix m d ms ds bs a B =>
    obtain ⟨hm,hd,hb,high,ptr,fin,rows,rank,words⟩ := ok
    change (n+width B).size ≤ _ at wn
    have val := (Nat.size_le_size (Nat.le_add_left (width B) n)).trans wn
    change Top.PRule w (.seq (code (SlideWorkspace.basisWidth ms ds bs 49))
      (code (SlideWorkspace.addSlot 50 50 49))) _ _ _ _
    apply Top.beginP
    stp2 Top.advanceP (g := 10) (glueWidthParent w B fp ms ds bs 49 a hf high slots hm hd hb (by decide) rows rank ptr fin val words)
    stp2 Top.lastP (add_meter_slot w fp n (width B) hf slots wn)
    · meter_reads

private theorem list_meters_in (w : Window) (xs : List Meter) (fp n : ℕ) (hf : 257<fp)
    (slots : fp+96≤w.hi) (ok : ∀ x∈xs, visitMeterFits w x)
    (budget : (n+(xs.map Meter.amount).sum).size≤(w.env 0).width)
    (room : Safe (termWrites fp) (xs.flatMap (parentTermArgs fp))) :
    Top.PRule w (code (seqs (xs.map Meter.text))) (termWrites fp) (field fp 50 n::xs.flatMap (parentTermArgs fp))
      [field fp 50 (n+(xs.map Meter.amount).sum)] (xs.map Meter.timeBound).sum := by
  induction xs generalizing n with
  | nil => exact (fun u h => ⟨u,0,Steps.skip w u,le_rfl,SameOutside.refl _ _,by simpa using h⟩)
  | cons x xs ih =>
    let rest := xs.flatMap (parentTermArgs fp)
    have kept : Safe (termWrites fp) rest := fun a ha => room a (List.mem_append_right _ ha)
    have wn : (n+x.amount+(xs.map Meter.amount).sum).size ≤ (w.env 0).width := by
      simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using budget
    have wv := (Nat.size_le_size (Nat.le_add_right (n+x.amount) (xs.map Meter.amount).sum)).trans wn
    have first := line_meter_in w x fp n hf slots (ok x (by simp)) wv
    let Q := Known (field fp 50 (n+x.amount)::rest)
    have head : Top.PFrag w (code x.text) (termWrites fp)
        (Known (field fp 50 n::(parentTermArgs fp x++rest))) Q x.timeBound :=
      first.weaken (fun _ h => ⟨h.1,((known_append ..).mp h.2).1⟩)
        (fun _ _ h fr out => ⟨out.1,transport kept fr ((known_append ..).mp h.2).2⟩) (fun _ => id) le_rfl
    have mapSeq (a b : Text) : code (.seq a b)=.seq (code a) (code b) := rfl
    simpa only [Top.PRule,seqs,mapSeq,List.foldr_cons,List.map_cons,List.sum_cons,List.flatMap_cons,rest,Nat.add_assoc]
      using head.seq (ih (n+x.amount) (fun y hy => ok y (by simp [hy])) wn kept)

set_option hygiene false in local macro "stp3 " t:term : tactic =>
  `(tactic| (apply $t; (· slide_read_sources); (· intro i h; meter_bounds)))
private theorem charge_parent_in (w : Window) (fp n old pk : ℕ) (hf : 257<fp) (room : fp+96≤w.hi)
    (wn : n.size≤(w.env 0).width) (wo : (old+arithmeticFee n).size≤(w.env 0).width)
    (wp : (max pk n).size≤(w.env 0).width) :
    Top.PRule w (code (SlideWorkspace.charge 50 12 13)) (ledgerChanges fp)
      [reg 14 fp,field fp 50 n,field fp 12 old,field fp 13 pk]
      [field fp 12 (old+arithmeticFee n),field fp 13 (max pk n)] 29 := by
  have oldW := (Nat.size_le_size (Nat.le_add_right old (arithmeticFee n))).trans wo
  have pkW := (Nat.size_le_size (le_max_left pk n)).trans wp
  have feeW := (Nat.size_le_size (Nat.le_add_left (arithmeticFee n) old)).trans wo
  have bill := Kern2.paidP (raw_charge_bank n old pk) (w := w) (fun u h => by
    obtain ⟨v,k,st,_,_,_⟩ := ShortPage.chargeP w n old pk (by omega) oldW wn pkW feeW u h
    exact ⟨v,k,st⟩)
  change Top.PRule w (seqs [MV.constants,readParent 50 154,readParent 12 216,readParent 13 217,
    code MV.charge,writeParent 12 216,writeParent 13 217]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+(3+(11+(3+(3+0))))))) ?_ (by decide)
  stp3 Top.advanceP (InstallWindow.constantsP w (by omega))
  stp Top.advanceP (read_parent_in w fp 50 n 154 hf (by omega) (Kern.bits_nat wn))
  stp Top.advanceP (read_parent_in w fp 12 old 216 hf (by omega) (Kern.bits_nat oldW))
  stp Top.advanceP (read_parent_in w fp 13 pk 217 hf (by omega) (Kern.bits_nat pkW))
  apply Top.advanceP bill
  · unfold literals; meter_reads
  · exact Finset.subset_union_left
  stp Top.advanceP (write_parent_in w fp 12 (old+arithmeticFee n) 216 (by decide) hf (by omega) (Kern.bits_nat wo))
  stp Top.advanceP (write_parent_in w fp 13 (max pk n) 217 (by decide) hf (by omega) (Kern.bits_nat wp))
  exact Top.finishP (by meter_reads)

theorem visit_meters_in (w : Window) (xs : List Meter) (fp old pk : ℕ) (hf : 257<fp) (slots : fp+96≤w.hi)
    (ok : ∀ x∈xs, visitMeterFits w x) (park : Safe (termWrites fp) (xs.flatMap (parentTermArgs fp))) :
    let n := (xs.map Meter.amount).sum
    n.size≤(w.env 0).width → (old+arithmeticFee n).size≤(w.env 0).width → (max pk n).size≤(w.env 0).width →
    Top.PRule w (code (SlideCalls.fee (xs.map Meter.text))) (parentFeeWrites fp)
      ([reg 14 fp,field fp 12 old,field fp 13 pk]++xs.flatMap (parentTermArgs fp))
      [field fp 12 (old+arithmeticFee n),field fp 13 (max pk n)] (4+((xs.map Meter.timeBound).sum+29)) := by
  intro n wn wo wp
  let data := xs.flatMap (parentTermArgs fp)
  let controls := [reg 14 fp,field fp 12 old,field fp 13 pk]
  have high (x : Meter) (h : x∈xs) : x.high := by
    have e := ok x h
    cases x with
    | matrix => exact e.2.2.2.1
    | vector => exact e.elim
  apply Kern2.paidP (fee_parent xs fp old pk hf high park)
  intro u h
  obtain ⟨c,d⟩ := (known_append controls data u).mp h
  have clear : Top.PRule w (code (SlideWorkspace.set 50 0)) {152,155,fp+50}
      [reg 14 fp] [field fp 50 0] 4 := by
    apply Top.beginP
    stp3 Top.advanceP (g := 3) (Top.constP w 152 0 (by omega) (by omega))
    exact Top.lastP (write_parent_in w fp 50 0 152 (by decide) hf (by omega) (by exact Nat.zero_le _))
      (by meter_reads) (by intro i h; meter_bounds) (by meter_reads)
  obtain ⟨a,i,first,_,f₁,zero⟩ := clear u ⟨c.1,trivial⟩
  have sub : ({152,155,fp+50}:Finset ℕ) ⊆ termWrites fp := by intro i h; meter_bounds
  have keepC : Safe (termWrites fp) controls := by
    simp only [controls,safe_cons,safe_nil,and_true,reg,field,park_scalar]
    meter_bounds
  obtain ⟨b,k,meters,_,f₂,out⟩ := list_meters_in w xs fp 0 hf slots ok (by simpa only [Nat.zero_add] using wn) park a
    ⟨zero.1,transport park (f₁.mono sub) d⟩
  have ctrl := transport keepC ((f₁.mono sub).trans f₂) c
  obtain ⟨v,s,bill,_,_,_⟩ := charge_parent_in w fp n old pk hf slots wn wo wp b
    ⟨ctrl.1,by simpa only [Nat.zero_add] using out.1,ctrl.2⟩
  exact ⟨v,i+(k+s),first.seq (meters.seq bill)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
