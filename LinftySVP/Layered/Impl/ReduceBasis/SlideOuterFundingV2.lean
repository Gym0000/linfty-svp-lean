import LinftySVP.Layered.Impl.ReduceBasis.SlideTourChargesV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideProjectionFeeV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeFrameV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open Preprocessing FasterSVP.GDD26 SlideShort

private def volumeBound (s : ℕ) :=
  SlideFrameCopy.copyFee (2*(s*s))+(9+(3+(15+(Kern.gramSteps s s (1024*(s+2)^2)+
    (SlideVolume.denSteps s s+(1+(SlideVolume.productSteps s (6*s*s+2*s+2)+(10+((13+5*(6*s*s+1))+2))))))+(3+(3+0)))))

private def projectionBound (s : ℕ) :=
  SlideFrameCopy.copyFee (2*(s*s)) +
    (9+(3+(3+(Kern.blockSteps s s s (1024*(s+2)^2)+(3+(SlideFrameCopy.copyFee (2*(s*s))+0))))))

private theorem volume_le {m d} (B : Mat m d) (k : ℕ) (ad : SlideOracleV2.Admissible B) :
    SlideGram.frameSteps B k ≤ volumeBound (C5.width B) := by
  let s := C5.width B
  have cols : d≤ s := by dsimp [s,C5.width]; omega
  have q : d-k≤ s := (Nat.sub_le ..).trans cols
  obtain ⟨a,_,eqA,ha⟩ := SlideVolume.prefixInteger B ad.independent (Nat.sub_le d k)
  have bitsA : bits (prefixVolume (denominator B) B (d-k)).num ≤ 6*s*s+1 := by
    rw [eqA,Rat.num_natCast]
    have ns := Nat.mul_le_mul_left (6*s) cols
    change a.size ≤ _
    apply Nat.size_le.mpr
    exact ha.trans_lt (Nat.pow_lt_pow_right (by decide) (by change 6*s*d<6*s*s+1; omega))
  simp only [SlideGram.frameSteps,volumeBound,SlideVolume.arraySteps,SlideVolume.tailSteps,SlideVolume.denSteps,
    SlideVolume.productSteps,SlideVolume.volumeWidth,SlideGramSize.gramWidth,SlideFrameCopy.copyFee,Kern.gramSteps,
    Kern.columnSteps,Kern.projSteps,Kern.coefSteps,Kern.axpySteps,Kern.binSteps,Kern.dotSteps,Kern.loopSteps]
  gcongr <;> first | exact bitsA | exact (by (dsimp [s,C5.width]; omega)) | exact cols | exact q

private theorem projection_le {m d} (B : Mat m d) (k : ℕ) (hk : k≤d) :
    blockFee B k ≤ projectionBound (C5.width B) := by
  have rows : m ≤ C5.width B := by unfold C5.width; omega
  have cols : d ≤ C5.width B := by unfold C5.width; omega
  have rank := hk.trans cols
  simp only [blockFee,projectionBound,SlideGramSize.gramWidth,SlideFrameCopy.copyFee,Kern.blockSteps,
    Kern.blockBodySteps,Kern.fillSteps,Kern.gramSteps,Kern.columnSteps,Kern.projSteps,Kern.coefSteps,
    Kern.axpySteps,Kern.binSteps,Kern.dotSteps,Kern.loopSteps]
  gcongr <;> assumption

private theorem large_width {m d} (B : Mat m d) (hd : 4≤d) (hm : d≤ m) : 48≤C5.width B := by
  have each (r : Fin m) (j : Fin d) : 3≤(encRat (B r j)).length := by rw [Encoding.encRat_length]; omega
  have cells := Finset.sum_le_sum (s := Finset.univ) (fun r _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => each r j))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at cells
  unfold C5.width
  rw [Encoding.size_eq_sum]
  nlinarith

private theorem polys {s : ℕ} (big : 48≤ s) : volumeBound s ≤ 8*(s+2)^8 ∧ projectionBound s ≤ 8*(s+2)^8 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le big
  simp only [volumeBound,projectionBound,SlideVolume.denSteps,SlideVolume.productSteps,SlideFrameCopy.copyFee,
    Kern.blockSteps,Kern.blockBodySteps,Kern.fillSteps,Kern.gramSteps,Kern.columnSteps,Kern.projSteps,
    Kern.coefSteps,Kern.axpySteps,Kern.binSteps,Kern.dotSteps,Kern.loopSteps]
  constructor <;> ring_nf <;> omega

/-- The two actual array paths together fit inside the final sixteen
eighth powers left after the V2 advance, caller, meters, head and B·U.
The initial volume debit retains its unused balance. -/
theorem outerPaid {m d k} (o : Oracle) (B : Mat m d) (l : Layout m d k (C5.slide o B k).calls)
    (ad : SlideOracleV2.Admissible B) (hq : 2≤d-k) (hk : d-k≤k) (ex : ExactUpTo o k) :
    SlideBudget.actual (SlideInner.volumePath l B)+SlideBudget.actual (projectionPath l (transformed o B k))
      ≤ availableAfterProduct o B l := by
  let C := transformed o B k
  let M := SlideShort.measure o B k
  have dim : 4≤d := by omega
  have kb : k≤d := by omega
  have rank : FullColRank C := fullColRank_mul_intMatrix B ad.independent _ (C5.slide_stopped o B ad.independent k hq hk ex).1
  have v := (SlideGram.volumeActual B l ad).trans ((volume_le B k ad).trans ((polys (large_width B dim ad.columns_le_rows)).1))
  have p := (projectionActual l C rank).trans ((projection_le C k kb).trans ((polys (large_width C dim ad.columns_le_rows)).2))
  have wB : C5.width B+2 ≤ M+2 := by dsimp only [M,SlideShort.measure]; omega
  have wC : C5.width C+2 ≤ M+2 := by dsimp only [C,M,SlideShort.measure]; omega
  have left := v.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left wB 8))
  have right := p.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left wC 8))
  have room := finalReserve o B l
  let debit := arithmeticFee M
  let used := SlideOracleV2.extra (projected o B k)+(249+suffixCost o B l)+productAllowance o B k
  change used+16*(M+2)^8 ≤ debit at room
  change _+SlideBudget.actual (projectionPath l C) ≤ (SlideInner.initialDebit B k-SlideInner.admin B k)+(debit-used)
  omega

theorem within_of_charges {m d} (o : Oracle) (s : SlideOracleV2.Interface o) (B : Mat m d) (k fp : ℕ)
    (ad : SlideOracleV2.Admissible B) (hq : 2≤d-k) (hk : d-k≤k) (ex : ExactUpTo o k) (hp : 257<fp)
    (charges : let l := canonical o (SlideOracleV2.shortArgs B k) fp hp
      Charges o B l (SlideInner.bitsOfVolume B k+1) 1 SlideInner.emptyLedger) :
    SlideOracleV2.ShortWithin s fp B k :=
  funded o s B k fp ad hq hk ex hp charges (outerPaid o B _ ad hq hk ex)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
