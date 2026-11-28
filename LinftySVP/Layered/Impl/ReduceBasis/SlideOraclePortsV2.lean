import LinftySVP.Layered.Impl.ReduceBasis.SlideOracleDomainV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideQueryV2
import LinftySVP.Layered.Impl.ReduceBasis.MVChildText
import LinftySVP.Layered.Impl.ReduceBasis.TopSelection

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit ArrayKernel C5
open ArrayAudit (facts)

def shortArgs {m d} (B : Mat m d) (k : ℕ) : SlidePort.Args m d := {basis := B, k := k}

/-- cslide's canonical frame, including the relocated answer and both log
cursors. The same bound and top work for every completion of this seed. -/
def ShortPath {m d} (code : Text) (fp : ℕ) (a : SlidePort.Args m d) (result : Run (Coeff d))
    (top : ℕ) (b : Budget) : Prop :=
  ∀ w, b.fits w → ∀ u : Memory, Represents (facts (SlidePort.seed fp a .shortVia)) u →
    ∃ v j, Steps w (MV.ChildText.short code) u v j ∧ j ≤ b.steps ∧ j ≤ result.work ∧
      SameOutside (Finset.Ico 3 257 ∪ Finset.Ico fp top) u v ∧ v 3 = (fp : ℤ) ∧
      v (fp+10) = (SlidePort.outputBase fp m d : ℤ) ∧
      SlidePort.decode .shortVia fp d (SlidePort.descBase fp m d) 0 v = result ∧
      v (fp+14) = ((SlidePort.descBase fp m d+5*result.calls.length : ℕ) : ℤ) ∧
      v (fp+15) = ((SlidePort.dataBase fp a .shortVia+SlidePort.wordsUsed result.calls : ℕ) : ℤ)

def ShortWithin {m d} {o : Oracle} (s : Interface o) (fp : ℕ) (B : Mat m d) (k : ℕ) :=
  ∃ top b, ShortPath s.code fp (shortArgs B k) (shortVia o B k) top b

/-- The two model callers both supply these rank facts and exactness.
The short kernel repays its internal advances before returning to the caller. -/
def ShortReturns {o : Oracle} (s : Interface o) : Prop :=
  ∀ {m d} (fp : ℕ) (B : Mat m d) (k : ℕ), Admissible B → 2 ≤ d-k → d-k ≤ k →
    ExactUpTo o k → 257 < fp → ShortWithin s fp B k

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
