import LinftySVP.Layered.Impl.ReduceBasis.SlidePlacedInstallDense

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePlacedInstall
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideInstall (fullChange changedBasis projectedBasis tailChange embedded bufferStart measureArg tailBasis finalChange)
open FasterSVP.GDD26 (intMatrixRat)

def Layout.product {m d} (l : Layout m d) : MatrixRoom m d where
  fp := l.fp
  b := l.bp
  u := fullChange l.base d
  out := changedBasis l.base d
  p := l.work
  high := l.high
  frameEnd := by change l.fp+96 ≤ l.work; placed_install_bounds l
  basisFrame := ⟨l.basisHigh,Or.inl l.basisEnd⟩
  changeFrame := ⟨by placed_install_bounds l,Or.inr (by change l.fp+96≤_; placed_install_bounds l)⟩
  outFrame := ⟨by placed_install_bounds l,Or.inr (by change l.fp+96≤_; placed_install_bounds l)⟩
  basisEnd := by placed_install_bounds l
  changeEnd := by placed_install_bounds l
  outEnd := by placed_install_bounds l

def meters {m d} (l : Layout m d) (a : SlidePort.Args m d) : List Meter :=
  [.matrix 0 1 2 l.bp a.basis,.vector 1 4 l.zp a.coeff,.matrix 0 1 21 (changedBasis l.base d) (SlideInstall.shifted a),
   .matrix 0 18 22 (projectedBasis l.base m d) (tailBasis a),.matrix 1 1 20 (fullChange l.base d) (SlideWire.changeGrid (C5.completion a.coeff))]

theorem measure {m d} (l : Layout m d) (a : SlidePort.Args m d) :
    ((meters l a).map Meter.amount).sum=measureArg a := by
  have tr : SlideWire.changeGrid (C5.completion a.coeff)=(intMatrixRat (C5.completion a.coeff)).transpose := rfl
  simp [meters,Meter.amount,measureArg,SlideInstall.installed,tr,LLL.transpose_width,Nat.add_assoc]

theorem paidMeasure {m d} (l : Layout m d) (a : SlidePort.Args m d) :
    let xs := meters l a
    PaidRule SlideInstall.meterText (feeWrites l.fp)
      ([reg 3 l.fp,field l.fp 12 0,field l.fp 13 0]++xs.flatMap (Meter.args l.fp))
      [field l.fp 12 (arithmeticFee (measureArg a)),field l.fp 13 (measureArg a)] (SlideInstall.meterFee a l.fp) := by
  intro xs
  have hi : ∀ x∈xs, x.high := by
    intro x hx; simp only [xs,meters,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> dsimp only [Meter.high] <;> placed_install_bounds l
  have safe : Safe (meterWrites l.fp) (xs.flatMap (Meter.args l.fp)) := by
    simp only [xs,meters,Meter.args,params,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,
      safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _) | (apply parkCoeff; intro _ _ _)
    all_goals simp only [meterWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; placed_install_bounds l
  have paid := paidFee xs l.fp 0 0 l.high hi safe
  dsimp only at paid; rw [measure,Nat.zero_add,Nat.zero_max] at paid
  exact paid

theorem measured {m d} (l : Layout m d) (a : SlidePort.Args m d) :
    let xs := meters l a
    Rule SlideInstall.meterText (feeWrites l.fp)
      ([reg 3 l.fp,field l.fp 12 0,field l.fp 13 0]++xs.flatMap (Meter.args l.fp))
      [field l.fp 12 (arithmeticFee (measureArg a)),field l.fp 13 (measureArg a)] := (paidMeasure l a).fragment

def area {m d} (l : Layout m d) := workArea l (SlideInstall.ceiling l.work m d) ∪ Finset.Ico l.dst (l.dst+2*(d*d))
def exit {m d} (l : Layout m d) (a : SlidePort.Args m d) (rp wp cnt : ℕ) :=
  let r := C5.install a.basis a.coeff
  [reg 3 l.fp,field l.fp 10 l.dst,field l.fp 12 r.localOps,field l.fp 13 r.peak,field l.fp 14 rp,field l.fp 15 wp,
   field l.fp 16 cnt,field l.fp 17 0,change l.dst r.out]

macro "placed_kernel_bounds" l:ident : tactic => `(tactic|
  (try simp only [area,Layout.product,applyArea,blockArea,feeWrites,meterWrites,lllArea,productArea,SlideInstall.ceiling,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   placed_install_bounds $l))
macro "placed_kernel_reads" l:ident : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; placed_kernel_bounds $l)
    | (apply park_plane; intro _ _ _; placed_kernel_bounds $l)
    | (apply parkCoeff; intro _ _ _; placed_kernel_bounds $l)))
macro "placed_kernel_step " l:ident t:term : tactic => `(tactic|
  (apply $t; (· placed_kernel_reads $l); (· intro _ _; placed_kernel_bounds $l)))
theorem upperBuffer {m d} (l : Layout m d) (addr n : ℕ) (lo : l.base≤addr) (hi : addr+n≤l.work) :
    Buffer l.fp l.work addr n := ⟨⟨by have := l.high; dsimp [Layout.base] at lo; omega,Or.inr lo⟩,hi⟩
macro "placed_buffer" l:ident : tactic => `(tactic|
  (apply upperBuffer $l <;> placed_install_bounds $l))

theorem blockPath {m d} (l : Layout m d) (a : SlidePort.Args m d) :
    let c := l.base
    Rule (SlideMatrices.blockMatrix 0 1 21 41 18 22) (blockArea l.fp l.work m d (d-1) (projectedBasis c m d))
      [reg 3 l.fp,field l.fp 0 m,field l.fp 1 d,field l.fp 21 (changedBasis c d),field l.fp 41 1,field l.fp 18 (d-1),
       field l.fp 22 (projectedBasis c m d),field l.fp 11 l.work,basis (changedBasis c d) (SlideInstall.shifted a)]
      [basis (projectedBasis c m d) (tailBasis a)] :=
  blockFrame (SlideInstall.shifted a) l.fp l.work _ _ 0 1 21 41 18 22 1 (d-1) l.high (by placed_install_bounds l)
    (by placed_buffer l) (by placed_buffer l) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem embedPath {m d} (l : Layout m d) (a : SlidePort.Args m d) :
    let c := l.base
    Rule (SlideMatrices.embedCombine 1 20 41 18 23 24) (productArea l.fp l.work d (embedded c m d))
      [reg 3 l.fp,field l.fp 1 d,field l.fp 20 (fullChange c d),field l.fp 41 1,field l.fp 18 (d-1),
       field l.fp 23 (tailChange c m d),field l.fp 24 (embedded c m d),field l.fp 11 l.work,
       change (fullChange c d) (C5.completion a.coeff),change (tailChange c m d) (C5.lll (tailBasis a)).out]
      [change (embedded c m d) (finalChange a)] :=
  embedFrame (C5.completion a.coeff) (C5.lll (tailBasis a)).out l.fp l.work _ _ _ 1 20 41 18 23 24 1 l.high
    (by placed_install_bounds l) (by placed_buffer l) (by placed_buffer l) (by placed_buffer l)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem tidyPath {m d} (l : Layout m d) (a : SlidePort.Args m d) :
    let w := measureArg a
    let t := C5.lll (tailBasis a)
    let r := C5.tidy a.basis (finalChange a)
    let old := arithmeticFee w+t.localOps
    let pk := max w t.peak
    Rule (SlideMatrices.tidy 0 1 2 24 10) (lllArea l.fp l.work m d l.dst)
      [reg 3 l.fp,field l.fp 0 m,field l.fp 1 d,field l.fp 2 l.bp,field l.fp 24 (embedded l.base m d),
       field l.fp 10 l.dst,field l.fp 11 l.work,field l.fp 12 old,field l.fp 13 pk,basis l.bp a.basis,change (embedded l.base m d) (finalChange a)]
      [change l.dst r.out,field l.fp 12 (old+r.localOps),field l.fp 13 (max pk r.peak)] :=
  tidyFrame a.basis (finalChange a) l.fp l.work l.bp _ l.dst 0 1 2 24 10 _ _ l.high (by placed_install_bounds l)
    ⟨⟨l.basisHigh,Or.inl l.basisEnd⟩,by placed_install_bounds l⟩ (by placed_buffer l)
    ⟨⟨l.outHigh,Or.inl l.outEnd⟩,by placed_install_bounds l⟩ (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Complete nested install. Its basis, queried coefficient and caller's output
all lie below the actual child frame. Its own saved-word range is protected. -/
theorem run {m d} (l : Layout m d) (a : SlidePort.Args m d) (rp wp cnt : ℕ) :
    Rule SlideProgram.install (area l) (inputs l a rp wp cnt) (exit l a rp wp cnt) := by
  let w := measureArg a
  have cap := numericalRoom l.work m d
  have p : l.work ≤ LLL.limit l.work m d := by omega
  unfold exit; rw [SlideInstall.install_model]
  apply SlideTidyFrame.seqBefore SlideInstall.denseTexts _ (SlideCount.retain (start l a rp wp cnt).fragment
    (by intro i hi; placed_kernel_bounds l) (fun _ _ _ _ h => h))
  apply beginRule
  placed_kernel_step l advance (applyFrame l.product 0 1 2 20 21 (by decide) (by decide) (by decide) (by decide) (by decide)
    a.basis (C5.completion a.coeff))
  placed_kernel_step l advance (blockPath l a)
  placed_kernel_step l advance (measured l a)
  placed_kernel_step l advance (lllFrame (tailBasis a) l.fp l.work (projectedBasis l.base m d) (tailChange l.base m d) 0 18 22 23 (arithmeticFee w) w l.high
    (by placed_install_bounds l) (by placed_buffer l) (by placed_buffer l)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  placed_kernel_step l advance (embedPath l a)
  placed_kernel_step l advance (tidyPath l a)
  exact finishRule (by placed_kernel_reads l)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlidePlacedInstall
