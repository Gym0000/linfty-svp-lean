import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Query
import LinftySVP.Layered.Enumeration.Impl.Terminal.Geometry

/-! # The live report and its update call, indexed

Legacy `priced_report` with the concrete candidate replaced by the frozen
`.reportUpdate` contract. The journal is stepped by the child. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Basic
open Main.Impl.Terminal Main.Impl.Compose Main.Impl.Terminal.Termination Moments Main.Impl.Merge

/-- Entry facts of a paid report. -/
structure ReportIn (P : Prices) (x : ScanPacket) (F : HProp) (J : Journal x.a.n) (best : Candidate x.a.B)
    (i : (OccurrenceList.ofList x.left).ID) (j : (OccurrenceList.ofList x.right).ID) (left : ℕ)
    (m : Memory) : Prop where
  own : Owns x.w (journalRep P x.a J ∗ (IsArray x.w.hi (P.handle x.a) ∗ F)) m
  wallet : Wallet x.a x.w x.req x.areas.incumbent (2*x.a.n) left m
  live : m 3 = 1
  phase : m (x.s+4) = 2
  slots : Report.Slots (m.update 244 x.s) x.s x.a.n (rowAddr (Packet.leftPtr x.w x.a.n) x.a.n i.val)
    (rowAddr (Packet.rightPtr x.w x.a.n x.left.length) x.a.n j.val) x.areas.incumbent x.areas.template x.c.ptr
  prefix_ : Packet.Stored m x.areas.template (Report.prefixWords x.a best)

def reportCost (P : Prices) (x : ScanPacket) : ℕ :=
  1+((84+60*rowBits x.a x.grid)*x.a.n+43+(1+updateFee x.a (P.callback.atInput x.a)))

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
