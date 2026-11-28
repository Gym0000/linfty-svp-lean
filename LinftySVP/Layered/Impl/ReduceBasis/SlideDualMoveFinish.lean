import LinftySVP.Layered.Impl.ReduceBasis.SlideDualMoveNumeric

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDualMove
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlidePrimal (Layout)
open private C5.ArithmeticProof.matRead from LinftySVP.Layered.Proofs.C5.Arithmetic

def lastTexts := [SlideMatrices.returnDual 1 19 20,SlideMatrices.applyChange 0 1 2 20 21,secondDebit,
  SlideMatrices.lll 0 1 21 22,SlideMatrices.combine 1 20 22 23,SlideMatrices.tidy 0 1 2 23 10]
def lastTop {m d hist} (l : Layout m d hist) := max (LLL.limit (work l) m d) (LLL.limit (work l) d d)
def lastArea {m d hist} (l : Layout m d hist) :=
  SlideDescriptors.bank ∪ {l.fp+12,l.fp+13,l.fp+42,l.fp+43,l.fp+44,l.fp+48,l.fp+49,l.fp+50} ∪
    Finset.Ico (Vpos l) (lastTop l) ∪ Finset.Ico l.dst (l.dst+2*(d*d))

def after {m d hist} (o : Oracle) (B : Mat m d) (l : Layout m d hist) :=
  let q := C5.primal o (reverseDual B)
  [reg 3 l.fp,field l.fp 12 (arithmeticFee (firstWidth B)+q.localOps),field l.fp 13 (max (firstWidth B) q.peak),
   field l.fp 14 (l.rp+5),field l.fp 15 (l.zp+d+2*(m*d)),field l.fp 16 (hist.length+1),change (Upos l) q.out]++fixed l B

def exitWords {m d hist} (l : Layout m d hist) (r : Run (Change d)) :=
  [reg 3 l.fp,field l.fp 12 r.localOps,field l.fp 13 r.peak,field l.fp 14 (l.rp+5),
    field l.fp 15 (l.zp+d+2*(m*d)),field l.fp 16 (hist.length+1),field l.fp 17 0,change l.dst r.out]

theorem model {m d} (o : Oracle) (B : Mat m d) :
    let q := C5.primal o (reverseDual B)
    let V := C5.returnDual q.out
    let C := C5.applyChange B V
    let w := secondWidth C q.out V
    let t := C5.lll C
    let s := C5.tidy B (combine V t.out)
    C5.dualMove o B=⟨s.out,arithmeticFee (firstWidth B)+q.localOps+arithmeticFee w+t.localOps+s.localOps,q.calls,
      max (max (max (max (firstWidth B) q.peak) w) t.peak) s.peak⟩ := by
  simp only [C5.dualMove,C5.ArithmeticProof.matRead,Bind.bind,C5.arithmetic,firstWidth,secondWidth,
    SlideHistory.tidy_calls,LLL.calls_nil,List.nil_append,List.append_nil,Nat.add_assoc,max_assoc]

macro "dual_last_bounds" l:ident : tactic => `(tactic|
  (try simp only [lastArea,lastTop,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   dual_num_bounds $l))
macro "dual_last_reads" l:ident : tactic => `(tactic|
  (slide_read_sources
   all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
   all_goals dual_last_bounds $l))


set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· dsimp only [p] at *; dual_last_reads l); (· intro i hi; dsimp only [p] at *; dual_last_bounds l)))
set_option maxHeartbeats 1350000 in
theorem finish {m d hist} (o : Oracle) (B : Mat m d) (l : Layout m d hist) :
    Rule (seqs lastTexts) (lastArea l) (after o B l) (exitWords l (C5.dualMove o B)) := by
  let q := C5.primal o (reverseDual B)
  let V := returnDual q.out
  let C := C5.applyChange B V
  let w := secondWidth C q.out V
  let t := C5.lll C
  let Z := combine V t.out
  let paid₁ := arithmeticFee (firstWidth B)+q.localOps
  let pk := max (firstWidth B) q.peak
  have high : 257<l.fp := by dual_layout l
  have endF : l.fp+96 ≤ work l := by dual_layout l
  let p := work l
  have bbuf : Buffer l.fp p l.bp (2*(m*d)) := ⟨⟨by dual_layout l,Or.inl l.basisEnd⟩,by dsimp [p]; dual_layout l⟩
  have dbuf : Buffer l.fp p l.dst (2*(d*d)) := ⟨⟨by dual_layout l,Or.inl l.resultEnd⟩,by dsimp [p]; dual_layout l⟩
  have ubuf : Buffer l.fp p (Upos l) (2*(d*d)) := by dsimp [p]; dual_buf l
  have vbuf : Buffer l.fp p (Vpos l) (2*(d*d)) := by dsimp [p]; dual_buf l
  have cbuf : Buffer l.fp p (Cpos l) (2*(m*d)) := by dsimp [p]; dual_buf l
  have wbuf : Buffer l.fp p (Wpos l) (2*(d*d)) := by dsimp [p]; dual_buf l
  have zbuf : Buffer l.fp p (UVpos l) (2*(d*d)) := by dsimp [p]; dual_buf l
  obtain ⟨bc,cu,uu⟩ := numericalRoom p d d
  have ratio : SizePass.limit p d d=LLL.uBase p d d := rfl
  have h₁ : LLL.limit p m d ≤ lastTop l := le_max_left ..
  have h₂ : LLL.limit p d d ≤ lastTop l := le_max_right ..
  have pp : p ≤ lastTop l := by omega
  have meter := chargeSecond l C q.out V paid₁ pk
  obtain ⟨b,go⟩ := meter
  have measured : Rule secondDebit (feeWrites l.fp)
      ([reg 3 l.fp,field l.fp 12 paid₁,field l.fp 13 pk]++(secondMeters l C q.out V).flatMap (Meter.args l.fp))
      [field l.fp 12 (paid₁+arithmeticFee w),field l.fp 13 (max pk w)] :=
    ⟨{b with steps := 4+(((secondMeters l C q.out V).map Meter.timeBound).sum+29)},go⟩
  rw [model]; unfold exitWords
  apply beginRule
  apply advance (returnDualFrame q.out l.fp p (Upos l) (Vpos l) 1 19 20 high endF ubuf vbuf (by decide) (by decide) (by decide))
  · dual_last_reads l
  · intro i hi; dsimp only [p] at *; dual_last_bounds l
  stp advance (applyFrame (product l) 0 1 2 20 21 (by decide) (by decide) (by decide) (by decide) (by decide) B V)
  stp advance measured
  stp advance (lllFrame C l.fp p (Cpos l) (Wpos l) 0 1 21 22 (paid₁+arithmeticFee w) (max pk w)
    high endF cbuf wbuf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  stp advance (combineFrame V t.out l.fp p (Vpos l) (Wpos l) (UVpos l) 1 20 22 23 high endF vbuf wbuf zbuf
    (by decide) (by decide) (by decide) (by decide))
  stp advance (tidyFrame B Z l.fp p l.bp (UVpos l) l.dst 0 1 2 23 10 (paid₁+arithmeticFee w+t.localOps) (max (max pk w) t.peak)
    high endF bbuf zbuf dbuf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact finishRule (by dsimp only [p] at *; dual_last_reads l)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDualMove
