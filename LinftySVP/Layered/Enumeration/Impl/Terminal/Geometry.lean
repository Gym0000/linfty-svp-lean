import LinftySVP.Layered.Enumeration.Impl.Terminal.Code
import LinftySVP.Layered.Impl.Terminal.Resources

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Moments
open Main.Impl.Terminal

theorem report_width {s : Image} {a : Input} {g z xs ys}
    (reach : TerminalAt s.base.image.reduction a g z xs ys)
    (i : (OccurrenceList.ofList xs).ID) (j : (OccurrenceList.ofList ys).ID) :
    WordBound a (wordsV ((OccurrenceList.ofList xs).value i - (OccurrenceList.ofList ys).value j)) := by
  let b := s.base
  have rw' := b.reducedWordsBound b.gammaWordsBound _ b.reductionGeometry
  have nw := b.nodeWordsBound _ b.reductionGeometry b.gammaSpan rw'
  have reports := b.reportWordsBound _ b.reductionGeometry (b.listWordsBound _ b.reductionGeometry nw)
  obtain ⟨⟨_,he,hr⟩,hx,hy⟩ := reach
  exact reports a g z (NodeAt.root he hr) xs ys hx hy _ (List.get_mem xs i) _ (List.get_mem ys j)

theorem push_rows_le {n : ℕ} (B : RationalBasis n) (j : Journal n) (v : Vec n) :
    (j.push B v).rows.length ≤ j.rows.length + 1 := by
  unfold Journal.push
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem overhead_le_callback (p : Prices) (paid : Covers p need) (a : Input) :
    overhead a.n a.S ≤ p.callback.atInput a :=
  (Nat.mul_le_mul_right (a.X^128) (by decide : 10^60 ≤ 10^61+1)).trans (paid a)

theorem report_glue_paid {s : Image} (paid : Covers s.prices need) {a : Input} {g z xs ys}
    (reach : TerminalAt s.base.image.reduction a g z xs ys) :
    (84+60*Main.Impl.Terminal.rowBits a g)*a.n + 3 + 100*(a.n+1)^2 + 1000 ≤
      s.prices.callback.atInput a := by
  have price := Main.Impl.Terminal.report_price s.base.reductionGeometry reach
  have cover := overhead_le_callback _ paid a
  omega

end LinftySVP.Layered.Enumeration.Impl.Terminal
