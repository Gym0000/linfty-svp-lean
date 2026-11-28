import LinftySVP.Layered.Impl.ReduceBasis.SlideShortLayout
import LinftySVP.Layered.Impl.ReduceBasis.SlideHeadPaid

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open FasterSVP.GDD26 (intMatrixRat)

def meters {m d k qs} (l : Layout m d k qs) (o : Oracle) (B : Mat m d) : List Meter :=
  [.matrix 0 1 2 l.bp B,.matrix 0 1 19 l.cp (transformed o B k),.matrix 0 5 20 l.hp (projected o B k),
   .matrix 1 1 18 l.up (SlideWire.changeGrid (C5.slide o B k).out),.vector 5 21 l.zp (o (projected o B k)).out]

def meterText := SlideCalls.fee [SlideCalls.basisSize 0 1 2,SlideCalls.basisSize 0 1 19,SlideCalls.basisSize 0 5 20,
  SlideCalls.basisSize 1 1 18,SlideCalls.coeffSize 5 21]
def meterCost {m d k qs} (l : Layout m d k qs) (o : Oracle) (B : Mat m d) := 4+(((meters l o B).map Meter.timeBound).sum+29)

theorem measured {m d k qs} (l : Layout m d k qs) (o : Oracle) (B : Mat m d) :
    ((meters l o B).map Meter.amount).sum=measure o B k := by
  have tr : SlideWire.changeGrid (C5.slide o B k).out=(intMatrixRat (C5.slide o B k).out).transpose := rfl
  simp [meters,Meter.amount,measure,tr,LLL.transpose_width,Nat.add_assoc]

macro "short_meter_bounds" l:ident : tactic => `(tactic|
  (try simp only [feeWrites,meterWrites,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_Ico] at *
   short_layout $l))
macro "short_meter_reads" l:ident : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; short_meter_bounds $l)
    | (apply park_plane; intro _ _ _; short_meter_bounds $l)
    | (apply parkCoeff; intro _ _ _; short_meter_bounds $l)))

theorem meterPaid {m d k qs} (l : Layout m d k qs) (o : Oracle) (B : Mat m d) (old pk : ℕ) :
    let n := measure o B k
    PaidRule meterText (feeWrites l.fp)
      ([reg 3 l.fp,field l.fp 12 old,field l.fp 13 pk]++(meters l o B).flatMap (Meter.args l.fp))
      [field l.fp 12 (old+arithmeticFee n),field l.fp 13 (max pk n)] (meterCost l o B) := by
  intro n
  have high : ∀ x∈meters l o B, x.high := by
    intro x hx
    simp only [meters,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> dsimp only [Meter.high] <;> short_layout l
  have safe : Safe (meterWrites l.fp) ((meters l o B).flatMap (Meter.args l.fp)) := by
    simp only [meters,Meter.args,params,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
      safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals first | apply (park_scalar ..).mpr
                    | (apply park_plane; intro _ _ _)
                    | (apply parkCoeff; intro _ _ _)
    all_goals short_meter_bounds l
  have go := paidFee (meters l o B) l.fp old pk l.high high safe
  dsimp only at go
  rw [measured] at go
  exact go

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
