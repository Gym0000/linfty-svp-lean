import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueControls
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveKernels
import LinftySVP.Layered.Impl.ReduceBasis.Kern3Any
import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueOperands

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open RegisterBounds (holes)
open ArrayAudit (facts)
open FasterSVP.GDD26 (intMatrixRat)
open private linearize from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunWords

/-- The initial numerical kernel only needs an actual path from its dense matrix input. -/
def InitialLLLIn (w : Window) {m d} (B : Mat m d) (q : ℕ) :=
  ∀ u, Known [reg 160 m,reg 161 d,reg 164 q,SlideMemory.basis q B] u →
    ∃ v k, Steps w LLL.arrayCode u v k

local macro "lll_bounds" : tactic => `(tactic|
  (simp only [lllWrites,numericalBank,Face.bankArea,RegisterBounds.holes,
    collectWrites,planeWrites,copySlotWrites,SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,
    Port.reg,LLL.owned,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_Ico,Finset.mem_Icc,show ctl=256 from rfl] at * <;> omega))
local macro "lll_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; exact fun h => (Finset.mem_sdiff.mp h).2 (by decide))
    | (apply (park_scalar ..).mpr; lll_bounds)
    | (apply park_plane; intro i lo hi; lll_bounds)))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· unfold basicWrites; lll_reads); (· intro i h; lll_bounds)))
private theorem lllFrameIn (w : Window) {m d} (B : Mat m d) (fp p src dst ds bs os old pk : ℕ)
    (hf : 257<fp) (fpEnd : fp+96 ≤ p) (fromB : Buffer fp p src (2*(m*d)))
    (toU : Buffer fp p dst (2*(d*d))) (dim : ds<96) (out : os<96) (baseSmall : bs<96)
    (di : ds≠48 ∧ ds≠42 ∧ ds≠12 ∧ ds≠13) (bi : bs≠48) (oi : os≠48 ∧ os≠42 ∧ os≠12 ∧ os≠13)
    (mh : m<w.hi) (dh : d<w.hi) (cap : LLL.limit p m d<w.hi)
    (input : ∀ i, bits (SlideWire.word B i) ≤ (w.env 0).width)
    (output : ∀ i, bits (SlideWire.word (SlideWire.changeGrid (lll B).out) i) ≤ (w.env 0).width)
    (bill : (old+(lll B).localOps).size ≤ (w.env 0).width) (peak : (max pk (lll B).peak).size ≤ (w.env 0).width)
    (raw : InitialLLLIn w B p) :
    let s := C5.lll B
    Top.PRule w (code (SlideMatrices.lll 0 ds bs os)) (lllWrites fp p m d dst)
      [reg 14 fp,field fp 0 m,field fp ds d,field fp bs src,field fp os dst,
        field fp 11 p,field fp 12 old,field fp 13 pk,SlideMemory.basis src B]
      [SlideMemory.change dst s.out,field fp 12 (old+s.localOps),field fp 13 (max pk s.peak)]
      (SlideLLL.arraySteps (show 257<p by omega) B+SlideLLL.wrapperFee m d) := by
  intro s
  obtain ⟨⟨sh,sf⟩,se⟩ := fromB
  obtain ⟨⟨dhigh,df⟩,de⟩ := toU
  simp only [SlideCalls.frameWords] at sf df
  let up := LLL.uBase p m d
  obtain ⟨bEnd,rEnd,uEnd⟩ := numericalRoom p m d
  change SizePass.baseR p m d+2*(m*d)=up at rEnd
  change up+2*(d*d) ≤ LLL.limit p m d at uEnd
  have hp : 257<p := by omega
  change Top.PRule w (seqs [code (SlideMatrices.copyMat 0 ds bs 11),code (SlideWorkspace.basic 0 ds 11),
    code LLL.arrayCode,writeParent 42 194,code (SlideWorkspace.collect 12 13),
    code (SlideMatrices.copyMat ds ds 42 os)]) _ _ _ _
  rw [show SlideLLL.arraySteps hp B+SlideLLL.wrapperFee m d=SlideFrameCopy.copyFee (2*(m*d))+
    (9+(SlideLLL.arraySteps hp B+(3+(15+(SlideFrameCopy.copyFee (2*(d*d))+0))))) by
    unfold SlideLLL.wrapperFee; omega]
  apply Top.beginP
  apply Top.advanceP (gluePlane w B fp 0 ds bs 11 src p hf sh hp (by omega) bi (by decide) (Or.inr se)
    (by omega) (by decide) dim baseSmall (by decide) mh dh (by omega) (by omega) input)
  · lll_reads
  · intro i h; lll_bounds
  apply Top.advanceP (glueBasic w fp 0 ds 11 m d p hf (by omega) (by decide) dim (by decide) mh dh (by omega))
  · lll_reads
  · intro i h; simp only [basicWrites] at h; lll_bounds
  adv (ShortPage.recoverPaid (raw_lll_bank B hp) raw)
  adv (write_parent_in w fp 42 up 194 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  adv (glueCollect w fp old pk s.localOps s.peak hf (by omega) bill peak)
  adv (gluePlane w (SlideWire.changeGrid s.out) fp ds ds 42 os up dst hf (by omega) dhigh
    (Or.inr (by omega)) (by decide) oi.1 (Or.inl (by omega)) (by omega) dim dim (by decide) out dh dh (by omega) (by omega) output)
  exact Top.finishP (by lll_reads)

theorem glueStart_of_initialLLL {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {w : Window} (fit : (reserveStar.budget p B).fits w) (raw : InitialLLLIn w B (firstScratch (p+2*m*d) d)) :
    WindowRun w (code prefixStart) (Represents (facts ((Rank.seed p B).insert ConditionPort.prefixCount d)))
      (Known (loopEntry B p (p+2*m*d) d)) := by
  let fp := p+2*m*d
  let up := fp+96
  let q := firstScratch fp d
  have rel : p+2*(m*d)=fp := by dsimp [fp]; ring
  have hf : 257<fp := by dsimp [fp]; omega
  have qEq : up+2*(d*d)=q := rfl
  have top := (reserve_frontier_room p B ad hp (j := 0) (Nat.zero_le d)).trans fit.1
  change q+5*_+10*reserveSlice m d (width B) ≤ w.hi at top
  have lim := reserve_lll q m d d (width B) le_rfl
  have space := reserve_local_cells m d (width B)
  have small : m+d+1≤1024*(m+d+2)^4 := by ring_nf; omega
  have wide := fit.2
  change reserveWords m d (width B)+_+2 ≤ (w.env 0).width at wide
  let x := m+d+2
  have hx : 2≤x := by dsimp [x]; omega
  have hd : d≤x := by dsimp [x]; omega
  have iu : width B+width (intMatrixRat (lll B).out) ≤ reserveWords m d (width B) := by
    apply linearize (x := x) (k := 303) hx
    intro e wb
    have ub := (C5.Widths.lll_output_power hx B ad.independent (by (dsimp [x]; omega)) hd wb).2
    exact (Nat.add_le_add wb ub).trans (by c5_matrix_bound hx)
  have vals (A : Mat d d) (hA : width A ≤ (w.env 0).width) := Kern.wordBits' A _ (fun i j =>
    ⟨(C5.Widths.entry_of_width A hA i j).num,(C5.Widths.entry_of_width A hA i j).den⟩)
  have hB := C5.Widths.entry_of_width B (show width B ≤ (w.env 0).width by omega)
  have lllBits := reserve_prefix_counters B ad 0 (Nat.zero_le d)
  rw [Condition.emptyPrefix B 0 (Or.inl rfl)] at lllBits
  obtain ⟨_,ops,peak⟩ := lllBits
  have dst : Buffer fp q up (2*(d*d)) := ⟨⟨by dsimp [up]; omega,Or.inr le_rfl⟩,qEq.le⟩
  have kern := lllFrameIn w B fp q p up 1 2 10 0 0 hf (by dsimp [up] at *; omega) (⟨⟨hp,Or.inl rel.le⟩,by dsimp [up] at *; omega⟩) dst
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
    (Kern.wordBits' B _ (fun i j => ⟨(hB i j).num,(hB i j).den⟩))
    (vals _ (by rw [Mapped.change_width]; omega)) (by simp; omega) (by simp; omega) raw
  apply gluePost (uniformPaid (prefix_start_uniform p B d hp ad))
  intro u pre
  have beginning := gluePost (uniformPaid (start_uniform p B d hp)) (w := w) (by
    intro a seed
    obtain ⟨known,count⟩ := Condition.raw_of_count p hp B d seed
    obtain ⟨matrix,start⟩ := Rank.seeded p hp B known
    obtain ⟨v,k,st,_⟩ := glueStartFrame w p m d d fp hf (by (change q<w.hi; omega)) (by omega) (by omega) (by omega) (by omega) a (by
      simp only [initialInput,known_cons,known_nil,and_true,reg,scalar_holds]
      exact ⟨matrix.height,matrix.columns,matrix.first,count,start⟩)
    exact ⟨v,k,st⟩)
  obtain ⟨a,i,head,stored,basisWord⟩ := beginning u pre
  have inputs := (known_append ..).mpr ⟨stored,show Known [SlideMemory.basis p B] a from ⟨basisWord,trivial⟩⟩
  obtain ⟨v,j,inside,_,fr,_⟩ := kern a (by
    apply Journal.read (j := .entry (startFields p m d d fp++[SlideMemory.basis p B]))
      (fun _ hit => known_of_mem inputs hit)
    unfold startFields initialControls initialLedger; slide_read_sources)
  have cnt : Known [reg 14 fp,field fp 1 d,field fp 9 d] a := by
    apply known_of_subset _ stored
    intro x hit; simp at hit
    rcases hit with rfl|rfl|rfl <;> simp [startFields,initialControls,fp]
  have after := transport (D := lllWrites fp q m d up) (xs := [reg 14 fp,field fp 1 d,field fp 9 d]) (by
    simp only [safe_cons,safe_nil,and_true]
    repeat' apply And.intro
    all_goals apply (park_scalar ..).mpr
    all_goals simp [lllWrites,numericalBank,holes,Face.bankArea,up] <;> dsimp [up] at qEq <;> omega) fr cnt
  obtain ⟨z,k,last,_⟩ := glueCountdown w fp d hf (by dsimp [up] at *; omega) (by omega) v after
  exact ⟨z,_,head.seq (inside.seq last)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
