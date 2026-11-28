import LinftySVP.Layered.Proofs.C5.WidthsExplicitTail
import LinftySVP.Layered.Proofs.C5.WidthsExplicitKernels
import LinftySVP.Layered.Impl.ReduceBasis.TopPublicSuffix

/-! Packed rational words, the transposed integer-change plane and the
operand widths consumed by the top copy, project, embed and apply rules. -/
namespace LinftySVP.Layered.Main.C5.Widths
open Algorithm Model FasterSVP.GDD26 Preprocessing
open Impl.ReduceBasis
open private embed_unit install_unit_all from LinftySVP.Layered.Proofs.C5.Slide
open private SlideSizeBounds.gram_mono from LinftySVP.Layered.Impl.ReduceBasis.SlideSizeOperandsV2

theorem entry_of_width {m d W} (B : Mat m d) (h : width B ≤ W) (i : Fin m) (j : Fin d) :
    Rational.Width (B i j) W := by
  have e := (Top.entry_bits_le_width B i j).trans h
  exact ⟨(Nat.le_add_right ..).trans e,(Nat.le_add_left ..).trans e⟩

theorem plane_of_width {m d W} (B : Mat m d) (h : width B ≤ W) :
    ∀ i, bits (SlideWire.word B i) ≤ W :=
  Top.wordBits B W (fun i j => ⟨(entry_of_width B h i j).num,(entry_of_width B h i j).den⟩)

theorem change_plane_of_width {d W} (U : Change d) (h : width (intMatrixRat U) ≤ W) :
    ∀ i, bits (SlideWire.word (SlideWire.changeGrid U) i) ≤ W :=
  Top.wordBits _ W (fun i j => ⟨(entry_of_width (intMatrixRat U) h j i).num,
    (entry_of_width (intMatrixRat U) h j i).den⟩)

theorem projected_words_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    ∀ i, bits (SlideWire.word (Top.projectedBlock (rounds A j.val).out j) i) ≤ stdWidth a :=
  plane_of_width _ (projected_width_std h j)

theorem selected_words_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    let M := Top.projectedBlock (rounds A j.val).out j
    ∀ i, bits ((selectCoeff M).out i) ≤ stdWidth a :=
  fun i => (coeff_word _ i).trans (selected_width_std h j)

theorem lifted_words_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    ∀ i, bits (SlideWire.word (Top.lifted (rounds A j.val).out j) i) ≤ stdWidth a :=
  plane_of_width _ (lifted_width_std h j)

theorem lifted_words_window {a : Input} {A : RationalBasis a.n} {w : Window} (h : Top.ReachableRequest a A)
    (sz : sized w a 2 (wordsB A)) (j : Fin a.n) :
    ∀ i, bits (SlideWire.word (Top.lifted (rounds A j.val).out j) i) ≤ (w.env 0).width :=
  fun i => Top.stdBelow sz (lifted_words_std h j i)

theorem int_entry_word {d W} (U : Change d) (h : width (intMatrixRat U) ≤ W) (i j : Fin d) :
    bits (U i j) ≤ W := by
  have n := (entry_of_width (intMatrixRat U) h i j).num
  change bits ((U i j : ℚ).num) ≤ W at n
  rwa [Rat.num_intCast] at n

theorem embed_operands_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    let U := Top.chosenChange (rounds A j.val).out j
    (∀ i k, bits (U i k) ≤ stdWidth a) ∧
      ∀ i k, bits (embed (d := a.n) j.val U i k) ≤ stdWidth a :=
  ⟨int_entry_word _ (install_width_std h j).1,int_entry_word _ (embed_width_std h j)⟩

theorem embed_operands_window {a : Input} {A : RationalBasis a.n} {w : Window} (h : Top.ReachableRequest a A)
    (sz : sized w a 2 (wordsB A)) (j : Fin a.n) :
    let U := Top.chosenChange (rounds A j.val).out j
    (∀ i k, bits (U i k) ≤ (w.env 0).width) ∧
      ∀ i k, bits (embed (d := a.n) j.val U i k) ≤ (w.env 0).width :=
  ⟨fun i k => Top.stdBelow sz ((embed_operands_std h j).1 i k),
    fun i k => Top.stdBelow sz ((embed_operands_std h j).2 i k)⟩

theorem projected_words_window {a : Input} {A : RationalBasis a.n} {w : Window} (h : Top.ReachableRequest a A)
    (sz : sized w a 2 (wordsB A)) (j : Fin a.n) :
    ∀ i, bits (SlideWire.word (Top.projectedBlock (rounds A j.val).out j) i) ≤ (w.env 0).width :=
  fun i => Top.stdBelow sz (projected_words_std h j i)

theorem operand_window {a : Input} {A : RationalBasis a.n} {w : Window} {m W}
    (sz : sized w a 2 (wordsB A)) (wd : Kern.Widths m W (stdWidth a)) :
    Kern.Widths m W (w.env 0).width :=
  ⟨wd.one,Top.stdBelow sz wd.le,Top.stdBelow sz wd.bin,Top.stdBelow sz wd.dot,Top.stdBelow sz wd.rnd⟩

/-- The pair of width premises of the physical suffixCoreP at the very
same data width that determines its step count. -/
theorem suffix_operands_window {a : Input} {A : RationalBasis a.n} {w : Window}
    (h : Top.ReachableRequest a A) (sz : sized w a 2 (wordsB A)) (j : Fin a.n) :
    let B := Top.lifted (rounds A j.val).out j
    let W := SlideSizeBounds.dataWidth B
    Kern.Widths a.n W (w.env 0).width ∧ Kern.SizeWidth B j.val W := by
  intro B W
  let M := Top.projectedBlock (rounds A j.val).out j
  have u := install_unit_all M (selectCoeff M).out
  have r : FullColRank B := fullColRank_mul_intMatrix _ (round_rank h _ j.isLt.le) _ (embed_unit _ (by omega) _ u)
  exact ⟨operand_window sz (lifted_kernel_std h j).operands,SlideSizeBounds.sizeOperands B r j.val⟩

theorem final_operands_window {a : Input} {A : RationalBasis a.n} {w : Window}
    (h : Top.ReachableRequest a A) (sz : sized w a 2 (wordsB A)) :
    let B := (rounds A a.n).out
    let W := SlideSizeBounds.dataWidth B
    Kern.Widths a.n W (w.env 0).width ∧ Kern.SizeWidth B 0 W :=
  ⟨operand_window sz (final_kernel_std h).operands,SlideSizeBounds.sizeOperands _ (round_rank h _ le_rfl) 0⟩

theorem dot_power {x n W k : ℕ} (hx : 2 ≤ x) (dim : n ≤ x) (w : W ≤ x^k) :
    1+n*(2*W+1) ≤ x^(k+10) := by c5_matrix_bound hx

theorem gram_power {m d x k} (hx : 2 ≤ x) (B : Mat m d) (b : width B ≤ x^k) :
    SlideGramSize.gramWidth B ≤ x^(2*k+16) := by unfold SlideGramSize.gramWidth; c5_matrix_bound hx

private theorem pool_power {x n W k : ℕ} (hx : 2 ≤ x) (dim : n ≤ x) (w : W ≤ x^k) :
    1+n*(2*W+1)+(3*W+2)+(2*W+1)+W ≤ x^(k+16) := by c5_matrix_bound hx

private theorem widths_of_pool {m W X : ℕ} (pos : 1 ≤ W)
    (pool : 1+m*(2*W+1)+(3*W+2)+(2*W+1)+W ≤ X) : Kern.Widths m W X :=
  ⟨pos,by omega,by omega,by omega,by omega⟩

private theorem gram_positive_width {m d} (B : Mat m d) : 1 ≤ SlideGramSize.gramWidth B := by
  change 0 < 1024*(width B+2)^2
  positivity

theorem project_operands_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    let B := (rounds A j.val).out
    let M := Top.projectedBlock B j
    let W := max (SlideGramSize.gramWidth B) (width M)
    Kern.Widths a.n W (stdWidth a) ∧ Kern.GramWidth B W ∧ ∀ r c, Rational.Width (M r c) W := by
  intro B M W
  have hx := two a
  have g := gram_power (k := 414) hx B (round_power h _ j.isLt.le)
  have high : W ≤ (scale a)^(2*414+16) := max_le g (raise hx (projected_power h j) (by decide))
  have pool : 1+a.n*(2*W+1)+(3*W+2)+(2*W+1)+W ≤ stdWidth a :=
    std (pool_power hx (dimension a) high) (by decide)
  exact ⟨widths_of_pool ((gram_positive_width B).trans (le_max_left ..)) pool,
    SlideSizeBounds.gram_mono (SlideGramSize.gramOperands B (round_rank h _ j.isLt.le)) (le_max_left ..),
    entry_of_width M (le_max_right ..)⟩

end LinftySVP.Layered.Main.C5.Widths
