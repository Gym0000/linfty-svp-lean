import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueFinishScalars

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 Mapped FasterSVP.GDD26

/-- Bounds consumed by the ledger join, the three width passes, and the final product. -/
structure GlueTailBounds (w : Window) {m d} (B : Mat m d) (s : Run (Change d)) (fp up limit : ℕ) : Prop where
  high : 257<up
  sep : up+2*(d*d)≤fp
  packet : preparedBase fp d < w.hi
  winner : limit+d ≤ w.hi
  dimension : d<w.hi
  nonzero : (svpPrepared (applyChange B s.out)).out ≠ 0
  operands : Mapped.widthArg B s.out+d+2 ≤ (w.env 0).width
  work : ∀ n ≤ (mappedSVP B s).work, n.size ≤ (w.env 0).width
  peak : (mappedSVP B s).peak ≤ (mappedSVP B s).work

theorem glueTailBounds (R : UniformPreparedResources) (tail : UniformPreparedSpec.Endpoint R)
    {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {w : Window} (fit : (reserveStar.budget p B).fits w) :
    let l := reserveStar.layout p B
    let s := conditioner B
    let fp := exitFrame l m d
    GlueTailBounds w B s fp (p+2*m*d+96) (preparedPointerLimit fp (applyChange B s.out)) := by
  intro l s fp
  let up := p+2*m*d+96
  let C := applyChange B s.out
  have hf : 257<up := by dsimp [up]; omega
  have sep : up+2*(d*d) ≤ l.cursor := visit_separation p B (reserveTop p B)
  have fpEq : fp=l.cursor+2*(m*d) := rfl
  have last := (tail B s fp up l.directory s.calls.length hf (by omega)).relative_bounds.2.1
  have fr := (reserve_frontier_room p B ad hp (j := d) le_rfl).trans fit.1
  rw [←reserve_exit_cursor] at fr
  change l.cursor+10*reserveSlice m d (width B) ≤ w.hi at fr
  have cells := reserve_local_cells m d (width B)
  have dense := reserve_basic_cells m (width B) (Nat.le_refl d)
  have small : 2*(m*d)+3+3*d ≤ 1024*(m+d+2)^4 := by ring_nf; omega
  have width : reserveWords m d (C5.width B)+_+2 ≤ (w.env 0).width := fit.2
  have wd := glueOperandWidths B ad
  change _ + C5.width (applyChange B s.out)+C5.width B+C5.width (intMatrixRat s.out)+
    zwidth (svpPrepared (applyChange B s.out)).out+d+2 ≤ reserveWords m d (C5.width B) at wd
  refine ⟨hf,(by omega),?_,?_,by omega,?_,?_,fun n h => (reserve_work_bits B ad h).trans (by omega),Top.FillPeak.exactGood B⟩
  · change fp+2+3*d<w.hi; omega
  · change preparedPointerLimit fp C ≤ fp+64*2^d*(m+d+2)^2 at last
    change preparedPointerLimit fp C+d≤w.hi; omega
  · have rank := fullColRank_mul_intMatrix B ad.independent s.out (conditioner_unit B ad.independent)
    intro zero
    apply ((prepared_shortest C rank ad.positive).2.1)
    change position C (svpPrepared C).out=0
    change (svpPrepared C).out=0 at zero
    simp [zero,position]
    exact Matrix.mulVec_zero C
  · change C5.width B+C5.width (applyChange B s.out)+C5.width (intMatrixRat s.out)+
        zwidth (svpPrepared (applyChange B s.out)).out+d+2 ≤ _
    omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
