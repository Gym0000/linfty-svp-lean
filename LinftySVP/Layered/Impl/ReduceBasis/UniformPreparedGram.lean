import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFragment
import LinftySVP.Layered.Impl.ReduceBasis.MVHeightGramDebitV2

/-! The Gram subcall of the height kernel fits its actual last physical pair,
including for a singular active matrix. The operand allowance is computed
from the finite family of rational quantities used by the Gram table. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV Preprocessing FasterSVP.GDD26
open UniformPreparedScore (wq width_of)
open private Height.canonical_entry from LinftySVP.Layered.Impl.ReduceBasis.MVHeightGramDebitV2
open private Gram.limitKey from LinftySVP.Layered.Impl.ReduceBasis.GramContract

private noncomputable def widest {ι : Type*} [Fintype ι] (f : ι → ℚ) : ℕ :=
  Finset.univ.sup (fun i => wq (f i))

private theorem le_widest {ι : Type*} [Fintype ι] (f : ι → ℚ) (i : ι) :
    wq (f i) ≤ widest f := Finset.le_sup (f := fun i => wq (f i)) (Finset.mem_univ i)

private def projectionDot {m d} (B : Mat m d) (j i : Fin d) :=
  col B j ⬝ᵥ rationalGS B i

noncomputable def gramWords {m d} (B : Mat m d) : ℕ :=
  1 + widest (fun ij : Fin m × Fin d => B ij.1 ij.2) +
    widest (fun jr : Fin d × Fin m => rationalGS B jr.1 jr.2) +
    widest (gsSq B) +
    widest (fun x : Fin d × Fin (d+1) × Fin m => Gram.projectedPrefix B (col B x.1) x.2.1.val x.2.2) +
    widest (fun ji : Fin d × Fin d => projectionDot B ji.1 ji.2) +
    widest (fun ji : Fin d × Fin d => projectionDot B ji.1 ji.2 / gsSq B ji.2) +
    widest (fun x : Fin d × Fin d × Fin m => projectionDot B x.1 x.2.1 / gsSq B x.2.1 * rationalGS B x.2.1 x.2.2)

/-- Each rational operand family has a finite index set even when a
Gram coefficient divides by zero in Lean's total rational arithmetic. -/
theorem gram_widths {m d} (B : Mat m d) : Kern.GramWidth B (gramWords B) := by
  constructor
  · intro r j
    apply width_of
    exact (le_widest (fun ij : Fin m × Fin d => B ij.1 ij.2) (r,j)).trans (by unfold gramWords; omega)
  · intro j r
    apply width_of
    exact (le_widest (fun jr : Fin d × Fin m => rationalGS B jr.1 jr.2) (j,r)).trans (by unfold gramWords; omega)
  · intro j
    exact width_of _ ((le_widest (gsSq B) j).trans (by unfold gramWords; omega))
  · intro j k hk r
    apply width_of
    exact (le_widest (fun x : Fin d × Fin (d+1) × Fin m => Gram.projectedPrefix B (col B x.1) x.2.1.val x.2.2)
      (j,⟨k,by omega⟩,r)).trans (by unfold gramWords; omega)
  · intro j i _
    apply width_of
    exact (le_widest (fun ji : Fin d × Fin d => projectionDot B ji.1 ji.2) (j,i)).trans (by unfold gramWords; omega)
  · intro j i _
    apply width_of
    exact (le_widest (fun ji : Fin d × Fin d => projectionDot B ji.1 ji.2 / gsSq B ji.2) (j,i)).trans
      (by unfold gramWords; omega)
  · intro j i _ r
    apply width_of
    exact (le_widest (fun x : Fin d × Fin d × Fin m => projectionDot B x.1 x.2.1 / gsSq B x.2.1 *
      rationalGS B x.2.1 x.2.2) (j,i,r)).trans (by unfold gramWords; omega)

def gramAllowance (m W : ℕ) := (1+m*(2*W+1))+(3*W+2)

noncomputable def gramBudget {m d} (p : ℕ) (B : Mat m d) : Budget :=
  let T := Gram.limit p m d
  let W := gramWords B
  ⟨Kern.gramSteps m d W, T, gramAllowance m W + addressBits T⟩

/-- The incoming parked registers may contain arbitrary caller data.
Only the actual Gram headers and dense matrix pairs occur in the entry. -/
theorem gramIn {m d} (p : ℕ) (B : Mat m d) (hp : 257 < p) :
    FragmentIn Gram.code (Height.gramArea p m d)
      (fun a => Gram.Static p m d (Height.parked a) ∧
        ∀ i j, Rational.Pair a (p+2*(i.val*d+j.val)) (B i j))
      (fun v => ∀ j : Fin d, Rational.Pair v (Gram.baseS p m d+2*j.val) (gsSq B j)) (gramBudget p B) := by
  let T := Gram.limit p m d
  let W := gramWords B
  let X := gramAllowance m W + addressBits T
  let h := Gram.headers p m d
  let l := Gram.layout p m d hp
  have room : 257 ≤ T ∧ m ≤ T ∧ d ≤ T := by
    simp only [T,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]
    omega
  have top : Kern.HeadOK T h := by
    intro i z hit
    change Gram.headers p m d i = some z at hit
    unfold Gram.headers at hit
    split at hit <;> simp only [Option.some.injEq,reduceCtorEq] at hit <;> subst z <;>
      refine ⟨_,rfl,?_⟩ <;>
      simp only [T,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG] <;> omega
  have env : Kern.Env T X l h := ⟨top,fun key => Gram.limitKey hp key,room.1,Nat.le_add_left ..⟩
  have bounds : Kern.Widths m W X := by
    refine ⟨(by (unfold W gramWords; omega)),?_,?_,?_,?_⟩ <;> dsimp [X,gramAllowance] <;> omega
  have table := Kern.tableB env bounds (Gram.Static.initial p m d) B ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    (gram_widths B) le_rfl room.2.1 room.2.2
  rintro w fit a ⟨stat,cells⟩
  obtain ⟨v,k,run,fee,_⟩ := table.run w fit.1 fit.2 a (Height.canonical_entry B hp stat cells)
  obtain ⟨v',ref,fr,out⟩ := Height.gram_path B p hp a stat cells
  obtain rfl : v = v' := ref.memory run
  exact ⟨v,k,run,fee,fr,out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
