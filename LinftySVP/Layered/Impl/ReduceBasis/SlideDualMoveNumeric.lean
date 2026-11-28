import LinftySVP.Layered.Impl.ReduceBasis.SlideDualMoveLayout

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDualMove
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlidePrimal (Layout)
open FasterSVP.GDD26 (intMatrixRat)

def firstMeters {m d hist} (l : Layout m d hist) (B : Mat m d) : List Meter :=
  [.matrix 0 1 2 l.bp B,.matrix 0 1 18 (Dpos l) (reverseDual B)]
def secondMeters {m d hist} (l : Layout m d hist) (C : Mat m d) (U V : Change d) : List Meter :=
  [.matrix 0 1 21 (Cpos l) C,.matrix 1 1 19 (Upos l) (SlideWire.changeGrid U),
   .matrix 1 1 20 (Vpos l) (SlideWire.changeGrid V)]
def firstWidth {m d} (B : Mat m d) := width B+width (reverseDual B)
def secondWidth {m d} (C : Mat m d) (U V : Change d) := width C+width (intMatrixRat U)+width (intMatrixRat V)
def firstDebit := SlideCalls.fee [SlideCalls.basisSize 0 1 2,SlideCalls.basisSize 0 1 18]
def secondDebit := SlideCalls.fee [SlideCalls.basisSize 0 1 21,SlideCalls.basisSize 1 1 19,SlideCalls.basisSize 1 1 20]

macro "dual_meter_room" l:ident : tactic => `(tactic|
  (simp only [firstMeters,secondMeters,Meter.args,params,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
     safe_cons,safe_nil,and_true]
   repeat' apply And.intro
   all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
   all_goals simp only [meterWrites,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico]
   all_goals dual_layout $l))

theorem chargeFirst {m d hist} (l : Layout m d hist) (B : Mat m d) :
    let xs := firstMeters l B
    PaidRule firstDebit (feeWrites l.fp)
      ([reg 3 l.fp,field l.fp 12 0,field l.fp 13 0]++xs.flatMap (Meter.args l.fp))
      [field l.fp 12 (arithmeticFee (firstWidth B)),field l.fp 13 (firstWidth B)] (4+((xs.map Meter.timeBound).sum+29)) := by
  intro xs
  have high : ∀ x∈xs, x.high := by
    intro a h; simp only [xs,firstMeters,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> dsimp only [Meter.high] <;> dual_layout l
  have f := paidFee xs l.fp 0 0 (by primal_layout l) high (by (dsimp only [xs]; dual_meter_room l))
  have eq : (xs.map Meter.amount).sum=firstWidth B := by simp [xs,firstMeters,Meter.amount,firstWidth]
  dsimp only at f; rw [eq,Nat.zero_add,Nat.zero_max] at f; exact f

theorem chargeSecond {m d hist} (l : Layout m d hist) (C : Mat m d) (U V : Change d) (old pk : ℕ) :
    let xs := secondMeters l C U V
    PaidRule secondDebit (feeWrites l.fp)
      ([reg 3 l.fp,field l.fp 12 old,field l.fp 13 pk]++xs.flatMap (Meter.args l.fp))
      [field l.fp 12 (old+arithmeticFee (secondWidth C U V)),field l.fp 13 (max pk (secondWidth C U V))]
      (4+((xs.map Meter.timeBound).sum+29)) := by
  intro xs
  have high : ∀ a∈xs, a.high := by
    intro a h; simp only [xs,secondMeters,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> dsimp only [Meter.high] <;> dual_layout l
  have safe : Safe (meterWrites l.fp) (xs.flatMap (Meter.args l.fp)) := by dsimp only [xs]; dual_meter_room l
  have f := paidFee xs l.fp old pk (by primal_layout l) high safe
  have tr (R : Change d) : SlideWire.changeGrid R=(intMatrixRat R).transpose := rfl
  have eq : (xs.map Meter.amount).sum=secondWidth C U V := by simp [xs,secondMeters,Meter.amount,secondWidth,tr,LLL.transpose_width,Nat.add_assoc]
  dsimp only at f; rw [eq] at f; exact f

def beforeTexts := [SlideMatrices.dual true 0 1 2 18,firstDebit]
def beforeArea {m d hist} (l : Layout m d hist) := dualArea l.fp (work l) (Dpos l) m d ∪ feeWrites l.fp
def before {m d hist} (l : Layout m d hist) (B : Mat m d) :=
  [reg 3 l.fp,field l.fp 12 (arithmeticFee (firstWidth B)),field l.fp 13 (firstWidth B),
   field l.fp 14 l.rp,field l.fp 15 l.zp,field l.fp 16 hist.length,basis (Dpos l) (reverseDual B)]++fixed l B++SlideShort.low.regs

macro "dual_buf" l:ident : tactic => `(tactic|
  (exact ⟨⟨by dual_layout $l,Or.inr (by dual_layout $l)⟩,by dual_layout $l⟩))
macro "dual_num_bounds" l:ident : tactic => `(tactic|
  (try simp only [beforeArea,dualArea,product,applyArea,lllArea,productArea,feeWrites,meterWrites,SlideDescriptors.bank,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   dual_layout $l))
macro "dual_num_reads" l:ident : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; dual_num_bounds $l)
    | (apply park_plane; intro _ _ _; dual_num_bounds $l)))

theorem reverse {m d hist} (l : Layout m d hist) (B : Mat m d) :
    Rule (SlideMatrices.dual true 0 1 2 18) (dualArea l.fp (work l) (Dpos l) m d)
      [reg 3 l.fp,field l.fp 0 m,field l.fp 1 d,field l.fp 2 l.bp,field l.fp 18 (Dpos l),field l.fp 11 (work l),basis l.bp B]
      [basis (Dpos l) (reverseDual B)] :=
  dualFrame B l.fp (work l) l.bp (Dpos l) 0 1 2 18 (by dual_layout l) (by dual_layout l)
    ⟨⟨by dual_layout l,Or.inl l.basisEnd⟩,by dual_layout l⟩ (by dual_buf l) (by decide) (by decide) (by decide) (by decide)

noncomputable def beforeFee {m d hist} (l : Layout m d hist) (B : Mat m d) :=
  SlideBudget.actual (reverse l B)+(4+(((firstMeters l B).map Meter.timeBound).sum+29)+0)

theorem beginDual {m d hist} (l : Layout m d hist) (B : Mat m d) :
    PaidRule (seqs beforeTexts) (beforeArea l) (initial l B) (before l B) (beforeFee l B) := by
  apply startPaid
  apply advancePaid ((SlideBudget.paid_iff (reverse l B) _).mpr le_rfl)
  · dual_num_reads l
  · exact Finset.subset_union_left
  apply advancePaid (chargeFirst l B)
  · dual_num_reads l
  · exact Finset.subset_union_right
  exact finishPaid (by dual_num_reads l)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDualMove
