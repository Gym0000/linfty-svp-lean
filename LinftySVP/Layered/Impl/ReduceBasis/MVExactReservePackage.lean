import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveCursor
import LinftySVP.Layered.Impl.ReduceBasis.ShortPagePackage

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5

theorem reserve_exit_cursor {m d} (p : ℕ) (B : Mat m d) :
    (reserveStar.layout p B).cursor = visitNode p B d + 5*(conditionPrefix B d).calls.length := by
  simp only [reserveStar,visitExit,visitNode,min_self]

theorem reserve_exit_room {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    (hp : 257<p) :
    exitFrame (reserveStar.layout p B) m d + reserveSlice m d (width B) ≤ reserveTop p B := by
  have room := reserve_frontier_room p B ad hp (j := d) le_rfl
  have setup := reserve_start p m d (width B)
  have mat : 2*(m*d) ≤ reserveSlice m d (width B) := by
    unfold firstScratch at setup
    rw [← Nat.mul_assoc]
    omega
  rw [exitFrame,reserve_exit_cursor]
  omega

/-- rbc's prefix placement, including the initial LLL scratch and the
flattened directory at the true exit cursor. -/
theorem reserve_visit_placement {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    (hp : 257<p) : VisitPlacement p B reserveStar hp := by
  have flat := reserve_exit_room p B ad hp
  refine ⟨rfl,?_,?_⟩
  · let q := firstScratch (p+2*m*d) d
    let s := reserveSlice m d (width B)
    have start : q ≤ p+s := reserve_start ..
    have ll : LLL.limit q m d ≤ q+s := reserve_lll _ _ _ _ _ le_rfl
    have two : 2*s ≤ (16*(d+2))*s := Nat.mul_le_mul_right _ (by omega)
    have room := reserve_slice_total m d (width B)
    change LLL.limit q m d ≤ p+reserveCells m d (width B)
    change 16*(d+2)*s ≤ _ at room
    omega
  · change (reserveStar.layout p B).cursor ≤ reserveTop p B
    unfold exitFrame at flat
    omega

theorem reserve_joined_area {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    (hp : 257<p) : (joinedArea (p+2*m*d) (reserveStar.layout p B) m d).hi ≤ reserveTop p B := by
  let fp := exitFrame (reserveStar.layout p B) m d
  have room := reserve_exit_room p B ad hp
  have prep := UniformPreparedSpec.preparedTop_le fp m d
  refine max_le le_rfl (max_le ((reserve_lll fp m d d (width B) le_rfl).trans room) ?_)
  exact prep.trans ((Nat.add_le_add_left (reserve_basic_cells m (width B) (Nat.le_refl d)) fp).trans room)

theorem reserve_physical (runs : ReservedRuns reserveStar) :
    ShortPage.Physical (reserved_exact reserveStar runs) reserveCells reserveWords := by
  intro m d p B ad hp
  exact ⟨reserve_joined_area p B ad hp, le_rfl, le_rfl⟩

def reserve_polynomial : ShortPage.ChildPolynomial reserveCells reserveWords where
  spaceConst := 1
  spaceDim := 128
  spaceWidth := 1
  wordConst := 1
  wordDim := 304
  wordWidth := 1
  spaceLaw := by intros; simp [reserveCells]
  wordLaw := by intros; simp [reserveWords]
  spaceDegree := by decide
  wordDegree := by decide

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
