import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLParts
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageLLLPage
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageQueryWidths

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open FasterSVP.GDD26 Preprocessing C5.Widths
open private ShortPage.transform_limit from LinftySVP.Layered.Impl.ReduceBasis.ShortPageLLLPage

/-- The widths field of ckern2's LLLPieces on a visited positive-fuel
state. This includes operands of the size pass, change composition and
the max/ledger update, with the extra iteration control unit. -/
theorem visit_widths {m d f A U ops pk fp} {B : Mat m d} {a : Input} (v : Kern2.Visit B (f+1) A U ops pk)
    (rank : FullColRank B) (hm : m ≤ scale a) (hd : d ≤ scale a)
    {e : ℕ} (wb : width B ≤ (scale a)^e) (degree : 2*(e+68)+70 ≤ 1536)
    (w : Window) (fit : (Placements.pageBudget a fp 0).fits w) :
    Kern2.VisitWidths (w.env 0).width (SlideSizeBounds.dataWidth A) (SlideLLL.transformWidth B A) B A U ops pk := by
  have hx := two a
  have cap := std_in_page fit
  obtain ⟨full,kw,wa,_,wc,wv⟩ := visit_data v rank hm hd wb (by omega)
  have wt := ShortPage.transform_limit hx hm hd wb wa (data_power hx A hm hd wa)
  have ru := SlideLLL.transformWidths B A U rank (physical_visit v).1 full
  let n := LLL.chargeWidth B A (reduceSuffix A 0) (LLL.updated A U)
  obtain ⟨cur,pk'⟩ := visit_debit v
  change ops+arithmeticFee n ≤ (lll B).localOps at cur
  change max pk n ≤ (lll B).peak at pk'
  have loc : (lll B).localOps ≤ (lll B).work := Nat.le_add_right ..
  have peak : (lll B).peak ≤ (lll B).work := Top.FillPeak.lllGood B
  have word {i : ℕ} (le : i ≤ (lll B).work+1) := (Nat.size_le_size le).trans ((lll_work_word a B rank (raise hx wb (by omega))).trans cap)
  have hpk := word (i := pk) (by omega)
  have hn := word (i := n) (by omega)
  have wd := kw.operands
  exact ⟨entry_of_width _ ((C5.Widths.std wa (by omega)).trans cap),
    entry_of_width _ ((C5.Widths.std wc (by omega)).trans cap),
    entry_of_width (intMatrixRat _) ((C5.Widths.std wv (by omega)).trans cap),hn,
    ⟨wd.one,wd.le.trans cap,wd.bin.trans cap,wd.dot.trans cap,wd.rnd.trans cap⟩,
    SlideSizeBounds.sizeOperands A full 0,ru.1,ru.2,((C5.Widths.std (dot_power hx hd wt) (by omega)).trans cap),
    word (i := ops+1+arithmeticFee n) (by omega),hpk,Top.fillNatDiffBits hn hpk⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
