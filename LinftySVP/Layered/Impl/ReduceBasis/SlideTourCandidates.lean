import LinftySVP.Layered.Impl.ReduceBasis.SlideTourSelect

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTour
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

def compareMeters {m d} (l : Tables m d) (X Y : Mat m d) : List Meter :=
  [.matrix 0 1 21 l.x X,.matrix 0 1 22 l.y Y]

def compareDebit := SlideCalls.fee [SlideCalls.basisSize 0 1 21,SlideCalls.basisSize 0 1 22]
def meterFee {m d} (l : Tables m d) (X Y : Mat m d) :=
  4+(((compareMeters l X Y).map Meter.timeBound).sum+29)
def bodyTexts := [SlideMatrices.applyChange 0 1 2 19 21,SlideMatrices.applyChange 0 1 2 20 22,compareDebit,
  SlideMatrices.squares 0 1 21 23,SlideMatrices.squares 0 1 22 24]++selectTexts

def ceiling {m d} (l : Tables m d) := max (LLL.limit l.work m d) (Gram.limit l.work m d)
def candidateArea {m d} (l : Tables m d) :=
  insert 9 SlideDescriptors.bank ∪ {l.fp+12,l.fp+13,l.fp+17,l.fp+42,l.fp+43,l.fp+48,l.fp+49,l.fp+50} ∪
    Finset.Ico l.x (ceiling l) ∪ Finset.Ico l.dst (l.dst+2*(d*d))

macro "tour_candidate_bounds" l:ident : tactic => `(tactic|
  (try simp only [candidateArea,ceiling,applyArea,Tables.product,SlideGram.squaresArea,selectArea,chooseArea,
    feeWrites,meterWrites,copyWrites,fieldWrites,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_Ico,show ctl=256 from rfl,Bool.false_eq_true,Bool.true_eq,ite_false,ite_true] at *
   tour_layout $l))
macro "tour_candidate_reads" l:ident : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; tour_candidate_bounds $l)
    | (apply park_plane; intro _ _ _; tour_candidate_bounds $l)))

theorem meter {m d} (l : Tables m d) (X Y : Mat m d) (old pk : ℕ) :
    let xs := compareMeters l X Y
    PaidRule compareDebit (feeWrites l.fp)
      ([reg 3 l.fp,field l.fp 12 old,field l.fp 13 pk]++xs.flatMap (Meter.args l.fp))
      [field l.fp 12 (old+arithmeticFee (width X+width Y)),field l.fp 13 (max pk (width X+width Y))] (meterFee l X Y) := by
  intro xs
  have high : ∀ a∈xs, a.high := by
    intro a ha; simp only [xs,compareMeters,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> dsimp only [Meter.high] <;> tour_layout l
  have safe : Safe (meterWrites l.fp) (xs.flatMap (Meter.args l.fp)) := by
    simp only [xs,compareMeters,Meter.args,params,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
      safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals simp only [meterWrites,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_Ico] <;> tour_layout l
  have f := paidFee xs l.fp old pk l.high high safe
  dsimp only at f
  simpa only [meterFee,compareDebit,Meter.text,xs,compareMeters,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Meter.amount] using f

theorem squarePath {m d} (l : Tables m d) (X : Mat m d) (second : Bool) :
    let src := if second then l.y else l.x
    let dst := if second then l.right else l.left
    let bs := if second then 22 else 21
    let os := if second then 24 else 23
    Rule (SlideMatrices.squares 0 1 bs os) (SlideGram.squaresArea l.fp l.work dst m d)
      [reg 3 l.fp,field l.fp 0 m,field l.fp 1 d,field l.fp bs src,field l.fp os dst,field l.fp 11 l.work,basis src X]
      [basis dst (SlideGram.squareRow X)] := by
  intro src dst bs os
  apply SlideGram.squaresFrame _ _ _ _ _ _ _ l.high (by tour_layout l)
  · cases second <;> exact ⟨⟨by dsimp [src]; tour_layout l,Or.inr (by dsimp [src]; tour_layout l)⟩,by dsimp [src]; tour_layout l⟩
  · cases second <;> exact ⟨⟨by dsimp [dst]; tour_layout l,Or.inr (by dsimp [dst]; tour_layout l)⟩,by dsimp [dst]; tour_layout l⟩
  · cases second <;> decide
  · cases second <;> decide

theorem productPath {m d} (l : Tables m d) (B : Mat m d) (U : Change d) (second : Bool) :
    let a := l.product second
    let us := if second then 20 else 19
    let os := if second then 22 else 21
    Rule (SlideMatrices.applyChange 0 1 2 us os) (applyArea a) (applyInputs a 0 1 2 us os B U)
      [basis a.out (C5.applyChange B U)] := by
  intro a us os
  exact applyFrame a 0 1 2 us os (by decide) (by decide) (by decide) (by cases second <;> decide) (by cases second <;> decide) B U

noncomputable def candidateFee {m d} (l : Tables m d) (B : Mat m d) (P Q : Change d) :=
  let X := C5.applyChange B P
  let Y := C5.applyChange B Q
  SlideBudget.actual (productPath l B P false)+(SlideBudget.actual (productPath l B Q true)+
    (meterFee l X Y+(SlideBudget.actual (squarePath l X false)+(SlideBudget.actual (squarePath l Y true)+selectFee d))))

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· tour_candidate_reads l); (· intro j hi; tour_candidate_bounds l)))
/-- Both candidates start in their real persisted planes. Compute both products
and both GS tables, account the width debit, compare and copy the selected P/Q. -/
theorem candidates {m d} (l : Tables m d) (B : Mat m d) (P Q : Change d) (i old pk : ℕ) :
    let X := C5.applyChange B P
    let Y := C5.applyChange B Q
    let b := flag X Y i
    let n := width X+width Y
    PaidRule (seqs bodyTexts) (candidateArea l)
      (header l i++[basis l.bp B,change l.p P,change l.q Q,field l.fp 12 old,field l.fp 13 pk])
      [field l.fp 17 b.toNat,change l.dst (if b then Q else P),field l.fp 12 (old+arithmeticFee n),field l.fp 13 (max pk n)]
      (candidateFee l B P Q) := by
  intro X Y b n
  have heap := SlideGram.extent l.work m d
  apply startPaid
  stp advancePaid ((SlideBudget.paid_iff (productPath l B P false) _).mpr le_rfl)
  stp advancePaid ((SlideBudget.paid_iff (productPath l B Q true) _).mpr le_rfl)
  stp advancePaid (meter l X Y old pk)
  stp advancePaid ((SlideBudget.paid_iff (squarePath l X false) _).mpr le_rfl)
  stp advancePaid ((SlideBudget.paid_iff (squarePath l Y true) _).mpr le_rfl)
  apply SlideInstall.keepPaid (selectPaid l i P Q X Y) (by intro j hi; tour_candidate_bounds l)
  · intro u h; apply Journal.read h; tour_candidate_reads l
  · intro u v h fr out
    apply Journal.read (Journal.record h fr out)
    tour_candidate_reads l

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTour
