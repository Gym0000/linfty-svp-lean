import LinftySVP.Layered.Proofs.C5.WidthsExplicitLLL
import LinftySVP.Layered.Proofs.C5.WidthsExplicitWords
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLSizePassV2

/-! Register-width allowances for the Lovász comparison, transform dot
products, and the cleared Gram volumes used to initialize LLL. -/
namespace LinftySVP.Layered.Main.C5.Widths
open Algorithm Model FasterSVP.GDD26 Preprocessing
open Impl.ReduceBasis
open private LLLCache.qwidth LLLCache.rwid LLLCache.broad from LinftySVP.Layered.Impl.ReduceBasis.LLLChoice
open private visit_magnitude from LinftySVP.Layered.Proofs.C5.WidthsExplicitLLL

theorem cache_width {m d W} (B : Mat m d) (g : Kern.GramWidth B W) : LLLCache.broad (BadPair.rows B) ≤ W := by
  have row (r : BadPair.Row d) (h : r ∈ BadPair.rows B) : r.width W := by
    obtain ⟨j,_,e⟩ := List.mem_filterMap.mp h
    dsimp only at e
    split at e
    · rename_i hj
      cases e
      exact ⟨g.sq _,g.sq j,g.dotv j _ (by dsimp; omega)⟩
    · cases e
  have scan (rs : List (BadPair.Row d)) (h : ∀ r ∈ rs, r.width W) : LLLCache.broad rs ≤ W := by
    induction rs with
    | nil => exact Nat.zero_le _
    | cons r rs ih =>
      obtain ⟨x,y,z⟩ := h r List.mem_cons_self
      change max (LLLCache.rwid r) (LLLCache.broad rs) ≤ W
      exact max_le (max_le (max_le x.num x.den) (max_le (max_le y.num y.den) (max_le z.num z.den)))
        (ih (fun q mem => h q (List.mem_cons_of_mem _ mem)))
  exact scan _ row

private theorem volume_power {m d x k} (hx : 2 ≤ x) (B : Mat m d) (hd : d ≤ x) (b : width B ≤ x^k) :
    SlideVolume.volumeWidth B ≤ x^(k+12) := by unfold SlideVolume.volumeWidth; c5_matrix_bound hx

private theorem potential_power {m d x k} (hx : 2 ≤ x) (B : Mat m d) (hd : d ≤ x) (b : width B ≤ x^k) :
    SlideLLL.potentialWidth B ≤ x^(k+20) := by
  unfold SlideLLL.potentialWidth SlideVolume.volumeWidth
  c5_matrix_bound hx

private theorem transform_scalar {m d x t b s : ℕ} (hx : 2 ≤ x) (hm : m ≤ x) (hd : d ≤ x)
    (wt : t ≤ x^590) (wb : b ≤ x^658) (sw : s ≤ x^(2*658+44)) :
    6*(SlideGramSize.inverseWidth d (t+t+m)+t+d+b+m)+3+s ≤ x^1376 := by
  unfold SlideGramSize.inverseWidth
  c5_matrix_bound hx

private theorem transform_power {m d x} (hx : 2 ≤ x) (T B : Mat m d) (hm : m ≤ x) (hd : d ≤ x)
    (wt : width T ≤ x^590) (wb : width B ≤ x^658) : SlideLLL.transformWidth T B ≤ x^1376 :=
  transform_scalar hx hm hd wt wb (data_power hx B hm hd wb)

private theorem twice_power {x w k : ℕ} (hx : 2 ≤ x) (hw : w ≤ x^k) : 2*w+1 ≤ x^(k+6) := by c5_matrix_bound hx
private theorem lovasz_power {x w k : ℕ} (hx : 2 ≤ x) (hw : w ≤ x^k) : 5*w+5 ≤ x^(k+10) := by c5_matrix_bound hx

theorem install_initial_operands_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A)
    (j : Fin a.n) :
    let T := installTail (Top.projectedBlock (rounds A j.val).out j)
    2*SlideLLL.potentialWidth T+1 ≤ stdWidth a ∧
      (∀ k, Rational.Width (LLL.partialPotential (denominator T) T k) (stdWidth a)) ∧
      ∀ i : Fin ((a.n-j.val)-1), let P := prefixVolume (denominator T) T i.val
           Rational.Width P (stdWidth a) ∧ Rational.Width (gsSq T i) (stdWidth a) ∧
           Rational.Width (P*gsSq T i) (stdWidth a) ∧ Rational.Width ((denominator T:ℚ)*denominator T) (stdWidth a) := by
  intro T
  have r : FullColRank T := tail_rank _ (projected_rank h j) (by omega)
  have wt : width T ≤ (scale a)^590 := (install_matrices h j).tail
  have hx := two a
  have hd : (a.n-j.val)-1 ≤ scale a := ((Nat.sub_le ..).trans (Nat.sub_le ..)).trans (dimension a)
  have p : SlideLLL.potentialWidth T ≤ (scale a)^610 := potential_power hx T hd wt
  have x := std (volume_power hx T hd wt) (by decide)
  refine ⟨std (twice_power hx p) (by decide),
    fun k => Kern.width_mono (SlideLLL.partialWidth T r k) (std p (by decide)),?_⟩
  intro i
  obtain ⟨a₁,a₂,a₃,a₄⟩ := SlideVolume.operands T r i
  exact ⟨Kern.width_mono a₁ x,Kern.width_mono a₂ x,Kern.width_mono a₃ x,Kern.width_mono a₄ x⟩

theorem install_swap_operands_std {a : Input} {A : RationalBasis a.n} (h : Top.ReachableRequest a A)
    (j : Fin a.n) {f U} (v : LLLVisit (installTail (Top.projectedBlock (rounds A j.val).out j)) f U) :
    let T := installTail (Top.projectedBlock (rounds A j.val).out j)
    let B := applyChange T U
    let W := SlideLLL.transformWidth T B
    1+((a.n-j.val)-1)*(2*W+1) ≤ stdWidth a ∧
      (∀ i k, Rational.Width (U i k : ℚ) (stdWidth a)) ∧
      (∀ i k, Rational.Width (sizeReductionChange B 0 i k : ℚ) (stdWidth a)) ∧
      5*LLLCache.broad (BadPair.rows (reduceSuffix B 0))+5 ≤ stdWidth a := by
  intro T B W
  have r : FullColRank T := tail_rank _ (projected_rank h j) (by omega)
  have hx := two a
  have hm := dimension a
  have hd : (a.n-j.val)-1 ≤ scale a := ((Nat.sub_le ..).trans (Nat.sub_le ..)).trans hm
  have wt : width T ≤ (scale a)^590 := (install_matrices h j).tail
  obtain ⟨wb,_,wc,_⟩ := visit_powers hx T r hm hd wt v
  change width B ≤ (scale a)^658 at wb
  change width (reduceSuffix B 0) ≤ (scale a)^658 at wc
  have full : FullColRank B := fullColRank_mul_intMatrix T r U (visit_magnitude r v).1
  have red : FullColRank (reduceSuffix B 0) := fullColRank_mul_intMatrix B full _ (sizeReductionChange_isUnit B 0)
  have bits : W ≤ (scale a)^1376 := transform_power hx T B hm hd wt wb
  have high := std bits (by decide)
  obtain ⟨u,c⟩ := SlideLLL.transformWidths T B U r rfl full
  have gram := gram_power hx (reduceSuffix B 0) wc
  have cache := (cache_width _ (SlideGramSize.gramOperands _ red)).trans gram
  exact ⟨std (dot_power hx hd bits) (by decide),
    fun i k => Kern.width_mono (u i k) high,fun i k => Kern.width_mono (c i k) high,
    std (lovasz_power hx cache) (by decide)⟩

end LinftySVP.Layered.Main.C5.Widths
