import LinftySVP.Layered.Proofs.C5.WidthsExplicitInstall
import LinftySVP.Layered.Impl.ReduceBasis.SlideSizeOperandsV2

/-! Public-width versions of the Gram and descending size-reduction
contracts, including the cross-products in rational arithmetic. -/
namespace LinftySVP.Layered.Main.C5.Widths
open Algorithm Model FasterSVP.GDD26 Preprocessing
open Impl.ReduceBasis
open private SlideSizeBounds.gram_mono from LinftySVP.Layered.Impl.ReduceBasis.SlideSizeOperandsV2
open private SlideGramSize.ofLength from LinftySVP.Layered.Impl.ReduceBasis.SlideGramOperandsV2
open private embed_unit install_unit_all from LinftySVP.Layered.Proofs.C5.Slide

private theorem descent_mono {m d u w} {B : Mat m d} (uw : u ≤ w) (n : ℕ)
    (hn : n ≤ d) (v : Point m) (h : Kern.DescentWidth B u n hn v) : Kern.DescentWidth B w n hn v := by
  induction n generalizing v with
  | zero => exact fun r => Kern.width_mono (h r) uw
  | succ n ih =>
    obtain ⟨vec,dot,ratio,round,prod,rest⟩ := h
    exact ⟨fun r => Kern.width_mono (vec r) uw,Kern.width_mono dot uw,Kern.width_mono ratio uw,
      round.trans uw,fun r => Kern.width_mono (prod r) uw,ih _ _ rest⟩

theorem size_mono {m d cut u w} {B : Mat m d} (h : Kern.SizeWidth B cut u) (uw : u ≤ w) :
    Kern.SizeWidth B cut w :=
  ⟨SlideSizeBounds.gram_mono h.gram uw,fun j hj => descent_mono uw _ _ _ (h.descent j hj),
    fun j i => (h.corr j i).trans uw,fun r j => Kern.width_mono (h.output r j) uw⟩

/-- The first field covers every residual, coefficient μ, GS vector and
squared norm and the whole descent. The last field gives the entry width
of the unorthogonalized Gram matrix. -/
structure KernelWords (a : Input) {m d} (B : Mat m d) (cut : ℕ) : Prop where
  stored : Kern.SizeWidth B cut (stdWidth a)
  operands : Kern.Widths m (SlideSizeBounds.dataWidth B) (stdWidth a)
  gram : ∀ i j, Rational.Width ((B.transpose*B) i j) (stdWidth a)

theorem data_power {m d x k} (hx : 2 ≤ x) (B : Mat m d) (hm : m ≤ x) (hd : d ≤ x)
    (wb : width B ≤ x^k) : SlideSizeBounds.dataWidth B ≤ x^(2*k+44) := by
  unfold SlideSizeBounds.dataWidth SlideSizeBounds.limit SlideSizeBounds.increase
    SlideGramSize.gramWidth SlideGramSize.residualWidth SlideVolume.volumeWidth
  c5_matrix_bound hx

theorem kernel_of_power {a : Input} {m d k} (B : Mat m d) (rank : FullColRank B)
    (hm : m ≤ scale a) (hd : d ≤ scale a) (wb : width B ≤ (scale a)^k)
    (budget : 2*k+54 ≤ 1536) (cut : ℕ) : KernelWords a B cut := by
  let W := SlideSizeBounds.dataWidth B
  have hx := two a
  have w : W ≤ (scale a)^(2*k+44) := data_power hx B hm hd wb
  have cap : 1+m*(2*W+1)+(3*W+2)+(2*W+1)+W ≤ stdWidth a :=
    std (k := 2*k+54) (by c5_matrix_bound hx) budget
  have wpos : 1 ≤ W := by
    change 0 < W
    dsimp only [W,SlideSizeBounds.dataWidth,SlideGramSize.gramWidth]
    positivity
  have rel : Kern.Widths m W (stdWidth a) := ⟨wpos,by omega,by omega,by omega,by omega⟩
  refine ⟨size_mono (SlideSizeBounds.sizeOperands B rank cut) rel.le,rel,?_⟩
  intro i j
  have entry := ((SlideGramSize.Common.input B).transpose.mul (SlideGramSize.Common.input B)).entry i j
  apply SlideGramSize.ofLength
  exact std (entry.trans (show 6*(width B+width B+m)+3 ≤ (scale a)^(2*k+54) by c5_matrix_bound hx)) budget

theorem round_kernel_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A)
    (t : ℕ) (ht : t ≤ a.n) (cut : ℕ) : KernelWords a (rounds A t).out cut :=
  kernel_of_power _ (round_rank h t ht) (dimension a) (dimension a) (round_power h t ht) (by decide) cut

theorem projected_kernel_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A)
    (j : Fin a.n) (cut : ℕ) : KernelWords a (Top.projectedBlock (rounds A j.val).out j) cut :=
  kernel_of_power _ (projected_rank h j) (dimension a) ((Nat.sub_le ..).trans (dimension a))
    (projected_power h j) (by decide) cut

theorem lifted_kernel_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) (j : Fin a.n) :
    KernelWords a (Top.lifted (rounds A j.val).out j) j.val := by
  let M := Top.projectedBlock (rounds A j.val).out j
  have unit := install_unit_all M (selectCoeff M).out
  have full : FullColRank (Top.lifted (rounds A j.val).out j) :=
    fullColRank_mul_intMatrix _ (round_rank h _ j.isLt.le) _ (embed_unit _ (by omega) _ unit)
  exact kernel_of_power _ full (dimension a) (dimension a) (lifted_power h j) (by decide) j.val

theorem final_kernel_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A) :
    KernelWords a (rounds A a.n).out 0 := round_kernel_std h _ le_rfl 0

end LinftySVP.Layered.Main.C5.Widths
