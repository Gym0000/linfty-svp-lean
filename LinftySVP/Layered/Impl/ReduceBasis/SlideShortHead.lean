import LinftySVP.Layered.Impl.ReduceBasis.SlideShortLayout
import LinftySVP.Layered.Impl.ReduceBasis.SlideHeadPaid

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

def headTexts := [SlideWorkspace.get 1 161,SlideWorkspace.get 5 163,SlideWorkspace.get 18 164,
  SlideWorkspace.get 21 165,SlideWorkspace.get 10 166,SlideHead.code]
def headArea {m d k qs} (l : Layout m d k qs) := SlideDescriptors.bank ∪ Finset.Ico l.dst (l.dst+d)

def headInputs {m d k qs} (l : Layout m d k qs) (U : Change d) (z : Coeff k) :=
  [reg 3 l.fp,field l.fp 1 d,field l.fp 5 k,field l.fp 18 l.up,field l.fp 21 l.zp,field l.fp 10 l.dst,
    change l.up U,coeff l.zp z]

macro "short_head_bounds" l:ident : tactic => `(tactic|
  (simp only [headArea,SlideHead.area,SlideHead.rowCells,SlideHead.arithmeticCells,SlideCount.scratch,
    SlideHead.inner,SlideHead.outer,Port.reg,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_Ico,show ctl=256 from rfl] at * <;> short_layout $l))
macro "short_head_reads" l:ident : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; short_head_bounds $l)
    | (apply park_plane; intro _ _ _; short_head_bounds $l)
    | (apply parkCoeff; intro _ _ _; short_head_bounds $l)))
macro "short_head_step " l:ident t:term : tactic => `(tactic|
  (apply $t; (· short_head_reads $l); (· intro _ _; short_head_bounds $l)))

private theorem rawHead {m d k qs} (l : Layout m d k qs) (U : Change d) (z : Coeff k) :
    PaidRule SlideHead.code (SlideHead.area l.dst d)
      [reg 161 d,reg 163 k,reg 164 l.up,reg 165 l.zp,reg 166 l.dst,change l.up U,coeff l.zp z]
      [coeff l.dst (U.mulVec (first z))] (SlideHead.stepFee d) := by
  apply (SlideHead.paid U z l.up l.zp l.dst).widen _ (fun _ h => ⟨h,trivial⟩) le_rfl
  intro u hu
  obtain ⟨rank,len,up,zp,dst,Udata,zdata,_⟩ := hu
  have zpos : 257<l.zp := by short_layout l
  have closed := SlideWire.toPairs (SlideWire.changeGrid U) l.up u Udata
  refine ⟨(scalar_holds ..).mp rank,(scalar_holds ..).mp len,(scalar_holds ..).mp up,
    (scalar_holds ..).mp zp,(scalar_holds ..).mp dst,by short_layout l,Or.inr zpos,by short_layout l,?_,?_,?_,?_⟩
  · intro i j; simpa [SlideWire.changeGrid] using (closed j i).num
  · intro i; rw [ite_eq_right (show l.zp≠0 by omega)]; exact zdata i
  · intro i j; simp only [Finset.mem_Ico]; short_layout l
  · intro i _; simp only [Finset.mem_Ico]; short_layout l

/-- Five frame loads followed by the two counted loops. All output words come
from the same physical product on the selected change and the last answer. -/
theorem headPaid {m d k qs} (l : Layout m d k qs) (U : Change d) (z : Coeff k) :
    PaidRule (seqs headTexts) (headArea l) (headInputs l U z)
      [coeff l.dst (U.mulVec (first z))] (15+SlideHead.stepFee d) := by
  rw [show 15+SlideHead.stepFee d=3+(3+(3+(3+(3+(SlideHead.stepFee d+0))))) by omega]
  apply startPaid
  short_head_step l advancePaid (SlideStraightCost.paid (loadField l.fp 1 d 161 l.high)
    (show SlideStraightCost.price (SlideWorkspace.get 1 161)=some 3 from rfl))
  short_head_step l advancePaid (SlideStraightCost.paid (loadField l.fp 5 k 163 l.high)
    (show SlideStraightCost.price (SlideWorkspace.get 5 163)=some 3 from rfl))
  short_head_step l advancePaid (SlideStraightCost.paid (loadField l.fp 18 l.up 164 l.high)
    (show SlideStraightCost.price (SlideWorkspace.get 18 164)=some 3 from rfl))
  short_head_step l advancePaid (SlideStraightCost.paid (loadField l.fp 21 l.zp 165 l.high)
    (show SlideStraightCost.price (SlideWorkspace.get 21 165)=some 3 from rfl))
  short_head_step l advancePaid (SlideStraightCost.paid (loadField l.fp 10 l.dst 166 l.high)
    (show SlideStraightCost.price (SlideWorkspace.get 10 166)=some 3 from rfl))
  short_head_step l advancePaid (rawHead l U z)
  exact finishPaid (by slide_read_sources)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
