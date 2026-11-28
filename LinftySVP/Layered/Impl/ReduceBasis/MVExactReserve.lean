import LinftySVP.Layered.Impl.ReduceBasis.MVExactReservedWindowV5
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunBounds

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5

/-- Space measured from the input packet, including the retained history of
every descending visit, the temporary child workspace and the prepared tail. -/
def reserveCells (m d W : ℕ) := 3^d * ((m+d+2)^128 * (W+2))

/-- Intrinsic operand bits. The address contribution is added at the actual
placement, after adding the displacement to the origin. -/
def reserveWords (m d W : ℕ) := (m+d+2)^304 * (W+2)

def reserveTop {m d} (p : ℕ) (B : Mat m d) := p + reserveCells m d (width B)

/-- The directory and first free word come from the actual descending visits
and their flattened descriptors. Only the high-water mark is a reservation. -/
def reserveStar : Reservations where
  layout := fun {_m d} p B => visitExit p B d (reserveTop p B)
  top := reserveTop
  width := fun {m d} p B => reserveWords m d (width B) + addressBits (reserveTop p B) + 2

theorem reserve_budget {m d} (p : ℕ) (B : Mat m d) :
    reserveStar.budget p B = ⟨(query (@exactMV) B).work + SlideOracleV2.extra B,
      reserveTop p B, reserveWords m d (width B) + addressBits (reserveTop p B) + 2⟩ := rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
