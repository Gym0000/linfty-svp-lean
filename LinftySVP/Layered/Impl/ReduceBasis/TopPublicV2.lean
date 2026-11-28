import LinftySVP.Layered.Impl.ReduceBasis.SlideTopV2
import LinftySVP.Layered.Impl.ReduceBasis.TopPublicRound

/-! The public-piece reduction for the revised oracle interface. The entry,
loop guards, cursors and natural differences are already proved in the
public window; only the six transactions of each round and the last pass
remain, at the actual root layout. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 Assembly

/-- All remaining resource obligations of the v2 row. -/
def PiecesV2 (s : SlideOracleV2.Interface (@exactMV)) : Prop :=
  ∀ (a : Input) (w : Window) (A : RationalBasis a.n),
    (SlideTopV2.installed s).available (SlideTopV2.installed s).reduction (.reduceBasis A) w →
    sized w a 2 (wordsB A) →
    (∀ j : Fin a.n, ∃ (selTop insTop : ℕ) (fees : Fin 6 → ℕ),
      RoundPieces (SlideQueryV2.code s) (MV.ChildText.short s.code) (rounds A j.val).out j
        (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)) w selTop insTop fees ∧
      selTop ≤ w.hi ∧ insTop ≤ w.hi ∧ roundFee fees+3 ≤ (oneRound (rounds A j.val).out j).work) ∧
    ∃ F, FinalPiece A w F ∧
      enterSteps+F+2 ≤ arithmeticFee (width (rounds A a.n).out+width (reduceSuffix (rounds A a.n).out 0))

theorem phasesV2_of_pieces (s : SlideOracleV2.Interface (@exactMV)) (h : PiecesV2 s) :
    SlideTopV2.PublicPhases s := by
  intro a w A hc sz
  obtain ⟨each,F,final,last⟩ := h a w A hc sz
  choose selTop insTop fees pieces sel ins paid using each
  refine ⟨enterSteps,F,fun j => if hj : j<a.n then roundFee (fees ⟨j,hj⟩) else 0,enterPublic w A,
    fun j => ⟨?_,?_⟩,finalPublic A w sz F final,last⟩
  · simp only [j.isLt,↓reduceDIte]
    exact roundPublic _ _ A w sz j _ _ _ (pieces j) (sel j) (ins j)
  · simp only [j.isLt,↓reduceDIte]
    exact paid j

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
