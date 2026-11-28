import LinftySVP.Layered.Impl.ReduceBasis.MVExactUniformTailV3
import LinftySVP.Layered.Impl.ReduceBasis.MVExactProviderJoinV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactFlattenV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactPrefixStartV4
import LinftySVP.Layered.Impl.ReduceBasis.MVExactPublishV3
import LinftySVP.Layered.Impl.ReduceBasis.TopConcrete
import LinftySVP.Layered.Impl.ReduceBasis.PlacementsRelative

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open ArrayAudit (facts)

/-- Keep the quantitative reservations as data so their projections are
available to the public placement proof without unfolding an existence proof. -/
structure Reservations where
  layout : ∀ {m d}, ℕ → Mat m d → PrefixLayout
  top : ∀ {m d}, ℕ → Mat m d → ℕ
  width : ∀ {m d}, ℕ → Mat m d → ℕ

def Reservations.budget (r : Reservations) {m d} (p : ℕ) (B : Mat m d) : Budget :=
  ⟨(query (@exactMV) B).work+SlideOracleV2.extra B,r.top p B,r.width p B⟩

structure ReservedRuns (r : Reservations) : Prop where
  prefixPath : ∀ {m d} (p : ℕ) (B : Mat m d), SlideOracleV2.Admissible B → 257 < p → PrefixPath p B d (r.layout p B)
  front : ∀ {m d} (p : ℕ) (B : Mat m d), SlideOracleV2.Admissible B → 257 < p → FrontFunded p B
  prepared : ∀ {m d} (p : ℕ) (B : Mat m d), SlideOracleV2.Admissible B → 257 < p →
    let l := r.layout p B
    ∃ limit, TailPrepared B (conditioner B) (exitFrame l m d) (p+2*m*d+96) l.directory (conditioner B).calls.length limit
  window : ∀ {m d} (p : ℕ) (B : Mat m d), SlideOracleV2.Admissible B → 257 < p →
    ∀ w, (r.budget p B).fits w → ∀ u, Represents (facts (Rank.seed p B)) u →
      ∃ v j, Steps w ReduceBasis.exactText u v j

/-- The public path supplies window safety only. The original numerical
transaction supplies the same count, coefficient, frame, cost and peak. -/
def reserved_exact (r : Reservations) (run : ReservedRuns r) : SlideOracleV2.Interface (@exactMV) where
  code := ReduceBasis.exactText
  area := fun {m d} p B => joinedArea (p+2*m*d) (r.layout p B) m d
  budget := r.budget
  heap := fun _ _ => le_rfl
  returns := by
    intro m d p B ad hp w fits u pre
    obtain ⟨v,j,st⟩ := run.window p B ad hp w fits u pre
    obtain ⟨limit,rk⟩ := run.prepared p B ad hp
    obtain ⟨b,go⟩ := exact_transaction p B (r.layout p B) hp ad (run.prefixPath p B ad hp) (run.front p B ad hp) limit rk
    obtain ⟨v',k,st',bill,fr,out⟩ := go b.window b.fits_window u pre
    obtain rfl : j=k := unique_steps st st'
    obtain rfl : v=v' := uniqueMemory st st'
    exact ⟨v,j,st,bill,bill,fr,out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
