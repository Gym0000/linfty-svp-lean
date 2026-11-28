import LinftySVP.Layered.Impl.ReduceBasis.SlideNestedStart
import LinftySVP.Layered.Impl.ReduceBasis.SlideLoopReserve
import LinftySVP.Layered.Impl.ReduceBasis.SlideShortContract

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInner
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort (Layout low)

def bitsOfVolume {m d} (B : Mat m d) (k : ℕ) := (prefixVolume (denominator B) B (d-k)).num.natAbs.size
def initialDebit {m d} (B : Mat m d) (k : ℕ) := arithmeticFee (width B+bitsOfVolume B k)
def texts := [SlideCalls.enterNested,SlideMatrices.volume 0 1 2 5 18 19,SlideNested.debitText,SlideMatrices.identity 1 10]

def prepared {m d k qs} (l : Layout m d k qs) (B : Mat m d) :=
  SlideShort.childInputs l B ++ [field l.work 12 (initialDebit B k),field l.work 13 (width B+bitsOfVolume B k),
    field l.work 17 0,field l.work 18 (bitsOfVolume B k+1),field l.work 19 (bitsOfVolume B k),change l.up (1 : Change d)]++low.regs

theorem volumePath {m d k qs} (l : Layout m d k qs) (B : Mat m d) :
    Rule (SlideMatrices.volume 0 1 2 5 18 19) (SlideGram.volumeArea l.work (l.work+96) m d)
      [reg 3 l.work,field l.work 0 m,field l.work 1 d,field l.work 2 l.bp,field l.work 5 k,
       field l.work 11 (l.work+96),basis l.bp B]
      [field l.work 18 (bitsOfVolume B k+1),field l.work 19 (bitsOfVolume B k)] :=
  SlideGram.volumeFrame B k l.work (l.work+96) l.bp (by short_layout l) (by omega)
    ⟨⟨by short_layout l,Or.inl (by short_layout l)⟩,by short_layout l⟩

noncomputable def prefixFee {m d k qs} (l : Layout m d k qs) (B : Mat m d) :=
  26+(SlideBudget.actual (volumePath l B)+(SlideNested.debitTime B+(SlideGram.identityFee d+0)))

def prefixArea {m d k qs} (l : Layout m d k qs) := SlideNested.startArea l.work ∪
  SlideGram.volumeArea l.work (l.work+96) m d ∪ feeWrites l.work ∪ SlideGram.identityArea l.up d

macro "slide_inner_bounds" l:ident : tactic => `(tactic|
  (try simp only [prefixArea,SlideNested.startArea,SlideGram.volumeArea,SlideGram.identityArea,feeWrites,meterWrites,
    SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at *
   short_layout $l))
macro "slide_inner_reads" l:ident : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; slide_inner_bounds $l)
    | (apply park_plane; intro _ _ _; slide_inner_bounds $l)))

/-- The allocated child frame computes the volume and fuel from the original
matrix, debits its measured width, and initializes the outer change to identity. -/
theorem prefixPaid {m d k qs} (l : Layout m d k qs) (B : Mat m d) :
    PaidRule (seqs texts) (prefixArea l) (SlideShort.childInputs l B) (prepared l B) (prefixFee l B) := by
  apply startPaid
  apply advancePaid (SlideNested.enter l.work (by short_layout l))
  · slide_inner_reads l
  · exact (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  apply advancePaid ((SlideBudget.paid_iff (volumePath l B) _).mpr le_rfl)
  · slide_inner_reads l
  · exact (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  apply advancePaid (SlideNested.debit B l.work l.bp (bitsOfVolume B k) (by short_layout l)
    ⟨by short_layout l,Or.inl (by short_layout l)⟩)
  · slide_inner_reads l
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  apply advancePaid (SlideGram.identityFrame l.work d l.up (by short_layout l) (by short_layout l))
  · slide_inner_reads l
  · exact Finset.subset_union_right
  exact finishPaid (by slide_inner_reads l)

/-- The parent can pay startup, the volume-width meter, the identity, the loop
controller and both frame invocations from the initial arithmetic debit. The
separately listed Gram/volume numerical computation uses the residual. -/
theorem admin_room {m d} (B : Mat m d) (k : ℕ) :
    let b := bitsOfVolume B k
    26+SlideNested.debitTime B+SlideGram.identityFee d+SlideLoopFrame.reserve d (b+1)+256 ≤ initialDebit B k := by
  intro b
  let t := width B+b+2
  have pos : 1 ≤ width B := by unfold C5.width; omega
  have dim : d ≤ width B := by unfold C5.width; omega
  have hi : 3 ≤ t := by dsimp [t]; omega
  have mfee := meter_polynomial (Meter.matrix 0 1 2 0 B)
  change (Meter.matrix 0 1 2 0 B).timeBound ≤ 100*(width B+2)^3 at mfee
  have meter := Nat.pow_le_pow_left (show width B+2 ≤ t by dsimp [t]; omega) 3
  have dd : d*d ≤ t*t := Nat.mul_le_mul (by dsimp [t]; omega) (by dsimp [t]; omega)
  have linear : d ≤ t*t := (show d ≤ t by dsimp [t]; omega).trans (Nat.le_mul_self _)
  have fuel : b+1 ≤ t*t := (show b+1 ≤ t by dsimp [t]; omega).trans (Nat.le_mul_self _)
  have quad : t^2 ≤ t^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have rest : SlideGram.identityFee d+SlideLoopFrame.reserve d (b+1) ≤ 200*t^3 := by
    simp only [SlideGram.identityFee,SlideLoopFrame.reserve,SlideLoopFrame.wrapper,SlideFuel.reserve,SlideFrameCopy.copyFee]
    nlinarith [Nat.one_le_pow 2 t (by omega)]
  have c : 400 ≤ 64*t^5 := by have h := Nat.pow_le_pow_left hi 5; norm_num at h; omega
  have big : 400*t^3 ≤ 64*t^8 := calc
    _ ≤ (64*t^5)*t^3 := Nat.mul_le_mul_right _ c
    _ = _ := by ring
  have small : 325 ≤ 100*t^3 := by have h := Nat.pow_le_pow_left hi 3; norm_num at h; omega
  change 26+(4+((Meter.matrix 0 1 2 0 B).timeBound+10)+29)+SlideGram.identityFee d+
    SlideLoopFrame.reserve d (b+1)+256 ≤ 64*t^8
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInner
