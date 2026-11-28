import LinftySVP.Layered.Impl.ReduceBasis.SlideOracleV2
import LinftySVP.Layered.Impl.ReduceBasis.MVBasicReturn

/-! Extract the exact outstanding physical premise for the existing dense
basic text. Its same-run output, history, borrowed address and frame are
already known independently of the resource argument. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit ArrayKernel C5 MV
open ArrayAudit (facts)

def BasicCostAt {m d} (p : ℕ) (B : Mat m d) : Prop :=
  ∃ b : Budget, ∀ w, b.fits w → ∀ u : Memory, Represents (facts (Rank.seed p B)) u →
    ∃ v j, Steps w Mapped.basicCode u v j ∧ j ≤ b.steps ∧ j ≤ (query (@basicMV) B).work + extra B

def BasicResources : Prop :=
  ∀ {m d} (p : ℕ) (B : Mat m d), Admissible B → 257 < p → BasicCostAt p B

noncomputable def basicProvider (bill : BasicResources) : Interface (@basicMV) := by
  classical
  let reserve {m d} (p : ℕ) (B : Mat m d) : Budget :=
    if h : Admissible B ∧ 257 < p then Classical.choose (bill p B h.1 h.2) else default
  refine {
    code := Mapped.basicCode
    area := fun {m d} p _ => Mapped.basicArea p m d
    budget := @reserve
    heap := fun _ _ => Mapped.basic_heap
    returns := ?_ }
  intro m d p B ad hp w fit u entry
  have h : Admissible B ∧ 257 < p := ⟨ad,hp⟩
  change (reserve p B).fits w at fit
  have budget : reserve p B = Classical.choose (bill p B ad hp) := dite_eq_left h
  rw [budget] at fit
  obtain ⟨v,j,path,upper,paid⟩ := Classical.choose_spec (bill p B ad hp) w fit u entry
  obtain ⟨v',actual,frame,borrow,decoded,work,peak,_,_⟩ := Mapped.basic_return p hp B u entry
  obtain rfl : v = v' := actual.memory path
  exact ⟨v,j,path,budget ▸ upper,paid,frame,borrow,decoded,work,peak⟩

/- The displaced rational and rectangular cases exercise the actual dense text. -/

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
