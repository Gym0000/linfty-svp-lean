import LinftySVP.Layered.Impl.ReduceBasis.Kern3Address
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageVisitWidths

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26
open C5.Widths
open private C5.denominator_le_bits from LinftySVP.Layered.Proofs.C5.Cost
open private ShortPage.tail_ledger from LinftySVP.Layered.Impl.ReduceBasis.ShortPageLLLVisit
open private ShortPage.transform_limit from LinftySVP.Layered.Impl.ReduceBasis.ShortPageLLLPage
open private C5.Widths.potential_power C5.Widths.twice_power C5.Widths.lovasz_power from LinftySVP.Layered.Proofs.C5.WidthsExplicitPassOperands
open private LLLCache.broad from LinftySVP.Layered.Impl.ReduceBasis.LLLChoice

/-- The arena bound and the actual fuel are the two address-side conditions. -/
def requiredTop {m d : ℕ} (p : ℕ) (B : Mat m d) := max (addressTop p m d) (LLL.initialFuel B)

theorem requiredTop_of_fuel_bound {p m d T : ℕ} (B : Mat m d) (rank : FullColRank B)
    (room : addressTop p m d ≤ T) (fuel : 4*(6*width B*d*d+2) ≤ T) : requiredTop p B ≤ T :=
  max_le room ((fuel_explicit B rank).trans fuel)

theorem rows_le_top {p m d T : ℕ} (room : addressTop p m d ≤ T) : m ≤ T := by
  have lim := gramLimit_le room
  unfold Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at lim
  omega

theorem relaxWidths {m W x X : ℕ} (s : Widths m W x) (wide : x ≤ X) : Widths m W X :=
  ⟨s.one,s.le.trans wide,s.bin.trans wide,s.dot.trans wide,s.rnd.trans wide⟩

theorem startWidths_std {a : Input} {p m d T X e : ℕ} (B : Mat m d) (rank : FullColRank B)
    (hm : m ≤ scale a) (hd : d ≤ scale a) (wb : width B ≤ (scale a)^e) (degree : 2*e+54 ≤ 1536)
    (prod : 2*SlideLLL.potentialWidth B+1 ≤ stdWidth a) (top : requiredTop p B ≤ T) (addr : T.size ≤ X)
    (wide : stdWidth a ≤ X) : StartWidths T X p m d B := by
  obtain ⟨room,fT⟩ := max_le_iff.mp top
  have kw := kernel_of_power B rank hm hd wb degree 0
  have ledger := ShortPage.tail_ledger B (LLL.initialFuel B) B 1 (arithmeticFee (LLL.initialWidth B)) (LLL.initialWidth B)
  rw [LLL.fromBasis_eq] at ledger
  have cost := (ShortPage.lll_work_word a B rank (raise (two a) wb (by omega))).trans wide
  have localBound : (lll B).localOps ≤ (lll B).work := Nat.le_add_right .. 
  have peak : (lll B).peak ≤ (lll B).work := Top.FillPeak.lllGood B
  have den : (denominator B).size ≤ width B := Nat.size_le.mpr
    ((C5.denominator_le_bits B).trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold C5.width; omega)))
  exact ⟨room,addr,rows_le_top room,fT,(SlideSizeBounds.sizeOperands B rank 0).gram,relaxWidths kw.operands wide,
    den.trans ((C5.Widths.std wb (by omega)).trans wide),potentialWidths_of_rank B rank,prod.trans wide,
    (Nat.size_le_size (show LLL.initialWidth B ≤ (lll B).work+1 by omega)).trans cost,
    (Nat.size_le_size (show 1+arithmeticFee (LLL.initialWidth B) ≤ (lll B).work+1 by omega)).trans cost⟩

theorem startWidths_of_power {a : Input} {p m d T X e : ℕ} (B : Mat m d) (rank : FullColRank B)
    (hm : m ≤ scale a) (hd : d ≤ scale a) (wb : width B ≤ (scale a)^e) (degree : 2*e+54 ≤ 1536)
    (top : requiredTop p B ≤ T) (addr : T.size ≤ X) (wide : stdWidth a ≤ X) : StartWidths T X p m d B := by
  have pW := C5.Widths.potential_power (two a) B hd wb
  exact startWidths_std B rank hm hd wb degree (C5.Widths.std (C5.Widths.twice_power (two a) pW) (by omega)) top addr wide

theorem visitWidths_std {a : Input} {m d f ops pk X e : ℕ} {B A : Mat m d} {U : Change d}
    (v : Visit B (f+1) A U ops pk) (rank : FullColRank B) (hm : m ≤ scale a) (hd : d ≤ scale a)
    (wb : width B ≤ (scale a)^e) (degree : 2*(e+68)+70 ≤ 1536) (wide : stdWidth a ≤ X) :
    VisitWidths X (SlideSizeBounds.dataWidth A) (SlideLLL.transformWidth B A) B A U ops pk := by
  have hx := two a
  obtain ⟨full,kw,wa,_,wc,wv⟩ := ShortPage.visit_data v rank hm hd wb (by omega)
  have wt := ShortPage.transform_limit hx hm hd wb wa (data_power hx A hm hd wa)
  have ru := SlideLLL.transformWidths B A U rank (ShortPage.physical_visit v).1 full
  let n := LLL.chargeWidth B A (reduceSuffix A 0) (LLL.updated A U)
  obtain ⟨cur,pk'⟩ := ShortPage.visit_debit v
  change ops+arithmeticFee n ≤ (lll B).localOps at cur
  change max pk n ≤ (lll B).peak at pk'
  have loc : (lll B).localOps ≤ (lll B).work := Nat.le_add_right ..
  have peak : (lll B).peak ≤ (lll B).work := Top.FillPeak.lllGood B
  have budget := (ShortPage.lll_work_word a B rank (raise hx wb (by omega))).trans wide
  have word {i : ℕ} (le : i ≤ (lll B).work+1) := (Nat.size_le_size le).trans budget
  have hpk := word (i := pk) (by omega)
  have hn := word (i := n) (by omega)
  have diff : bits ((n : ℤ)-pk) ≤ X := by
    by_cases h : n ≤ pk
    · exact bits_neg_le (T := pk) (abs_le.mpr ⟨by omega,by omega⟩) hpk
    · exact bits_neg_le (T := n) (abs_le.mpr ⟨by omega,by omega⟩) hn
  exact ⟨entry_of_width _ ((C5.Widths.std wa (by omega)).trans wide),
    entry_of_width _ ((C5.Widths.std wc (by omega)).trans wide),
    entry_of_width (intMatrixRat _) ((C5.Widths.std wv (by omega)).trans wide),hn,relaxWidths kw.operands wide,
    SlideSizeBounds.sizeOperands A full 0,ru.1,ru.2,(C5.Widths.std (dot_power hx hd wt) (by omega)).trans wide,
    word (i := ops+1+arithmeticFee n) (by omega),hpk,diff⟩

theorem chooseWidths_std {a : Input} {m d X : ℕ} {A : Mat m d} (rank : FullColRank A)
    (kw : KernelWords a (reduceSuffix A 0) 0) (wide : stdWidth a ≤ X)
    (lovasz : 5*LLLCache.broad (BadPair.rows (reduceSuffix A 0))+5 ≤ stdWidth a) : ChooseWidths X A := by
  have red := fullColRank_mul_intMatrix A rank _ (sizeReductionChange_isUnit A 0)
  exact ⟨(SlideSizeBounds.sizeOperands _ red 0).gram,relaxWidths kw.operands wide,lovasz.trans wide⟩

theorem visitBounds_of_power {a : Input} {m d X e : ℕ} (B : Mat m d) (rank : FullColRank B)
    (hm : m ≤ scale a) (hd : d ≤ scale a) (wb : width B ≤ (scale a)^e)
    (degree : 2*(e+68)+70 ≤ 1536) (wide : stdWidth a ≤ X) : VisitBounds X B := by
  intro n A U ops pk v
  obtain ⟨full,_,_,_,wc,_⟩ := ShortPage.visit_data v rank hm hd wb (by omega)
  have red := fullColRank_mul_intMatrix A full _ (sizeReductionChange_isUnit A 0)
  have kw := kernel_of_power _ red hm hd wc (by omega) 0
  have cache := (cache_width _ (SlideGramSize.gramOperands _ red)).trans (gram_power (two a) _ wc)
  exact ⟨chooseWidths_std full kw wide (C5.Widths.std (C5.Widths.lovasz_power (two a) cache) (by omega)),
    _,_,visitWidths_std v rank hm hd wb degree wide⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
