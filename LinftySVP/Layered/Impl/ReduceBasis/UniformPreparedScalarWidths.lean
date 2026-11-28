import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedControllers
import LinftySVP.Algorithm.SpaceFromTime

/-! A dimension-independent estimate for the acyclic register traces used
in the prepared meters. Addition costs one more bit. Products double the
word width. The starting allowance bounds the values of the supplied pins. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel MV SlideSteps
open private Algorithm.bits_emod_bound from LinftySVP.Algorithm.SpaceFromTime

def registerBound (m : Memory) (W : ℕ) := ∀ j, bits (m j) ≤ W

theorem registerBound.update {m : Memory} {W j z} (mem : registerBound m W) (word : bits z ≤ W) :
    registerBound (m.update j z) W := by
  intro i
  by_cases e : i=j
  · subst i; simpa using word
  · simpa [Finsupp.update_apply,e] using mem i

theorem registerBound.mono {m : Memory} {W X} (mem : registerBound m W) (h : W≤X) : registerBound m X :=
  fun i => (mem i).trans h

theorem image_bound (xs : List (ℕ × ℤ)) {W : ℕ} (h : ∀ rz∈xs, bits rz.2 ≤ W) : registerBound (registerImage xs) W := by
  induction xs with
  | nil => intro i; exact Nat.zero_le _
  | cons a xs ih =>
    exact (ih (fun rz hit => h rz (List.mem_cons_of_mem _ hit))).update (h a List.mem_cons_self)

def scalarOpBound (o : Structured.Op) (W : ℕ) : ℕ :=
  match o with
  | .const _ z => max W (bits z)
  | .add .. | .sub .. => W+1
  | .mul .. | .emod .. => 2*W
  | _ => W

private theorem op_nondec (o : Structured.Op) (W : ℕ) : W ≤ scalarOpBound o W := by
  cases o <;> simp [scalarOpBound] <;> omega

private theorem op_words (o : Structured.Op) {m : Memory} {W} (mem : registerBound m W) :
    (atomBudget o.instruction m).width ≤ scalarOpBound o W ∧ registerBound (o.eval m false) (scalarOpBound o W) := by
  have up := mem.mono (op_nondec o W)
  constructor
  · change (operands m o.instruction).toFinset.sup bits ≤ _
    apply Finset.sup_le
    intro z hz
    rw [List.mem_toFinset] at hz
    cases o <;> simp [Op.instruction,operands] at hz <;>
      first | contradiction | subst z; simp [scalarOpBound] | skip
    all_goals rcases hz with rfl|rfl <;> exact up _
  · cases o with
    | const d z => exact up.update (le_max_right ..)
    | add d a b => exact up.update (Random.bits_add_le _ _ (mem a) (mem b))
    | sub d a b => exact up.update (Random.bits_sub_le _ _ (mem a) (mem b))
    | mul d a b => exact up.update ((Random.bits_mul_le ..).trans (by have := mem a; have := mem b; dsimp [scalarOpBound]; omega))
    | emod d a b => exact up.update ((Algorithm.bits_emod_bound ..).trans (by have := mem a; have := mem b; dsimp [scalarOpBound]; omega))
    | ediv d a b => exact up.update ((Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)).trans (mem a))
    | load d p => exact up.update (mem _)
    | store p a => exact up.update (mem a)
    | fairBit d => exact up.update (Nat.zero_le _)

/-- This interprets the same finite scalar syntax as scalarTrace. A controller
with a machine loop supplies its own iteration bound separately. -/
def scalarWidthBound : Text → ℕ → ℕ
  | .skip,W | .whilePos ..,W => W
  | .atom o,W => scalarOpBound (o.lower bank 0) W
  | .seq t s,W => scalarWidthBound s (scalarWidthBound t W)
  | .ifPos _ t s,W => max (scalarWidthBound t W) (scalarWidthBound s W)

private theorem scalar_nondec (t : Text) (W : ℕ) : W ≤ scalarWidthBound t W := by
  induction t generalizing W with
  | skip | whilePos => exact le_rfl
  | atom => exact op_nondec .. 
  | seq a b ia ib => exact (ia W).trans (ib _)
  | ifPos r a b ia ib => exact (ia W).trans (le_max_left ..)

theorem scalar_width_bound (t : Text) {m : Memory} {W : ℕ} (oneW : 1≤W) (mem : registerBound m W) :
    (scalarTrace t m).2.width ≤ scalarWidthBound t W ∧ registerBound (scalarTrace t m).1 (scalarWidthBound t W) := by
  induction t generalizing m W with
  | skip | whilePos => exact ⟨Nat.zero_le _,mem⟩
  | atom o => exact op_words _ mem
  | seq a b ia ib =>
    obtain ⟨aw,am⟩ := ia oneW mem
    obtain ⟨bw,bm⟩ := ib (oneW.trans (scalar_nondec a W)) am
    exact ⟨max_le (aw.trans (scalar_nondec b _)) bw,bm⟩
  | ifPos r a b ia ib =>
    have rd := mem r.val
    simp only [scalarTrace,scalarWidthBound]
    split
    · obtain ⟨aw,am⟩ := ia oneW mem
      exact ⟨max_le ((rd.trans (scalar_nondec a W)).trans (le_max_left ..)) (aw.trans (le_max_left ..)),
        am.mono (le_max_left ..)⟩
    · obtain ⟨bw,bm⟩ := ib oneW mem
      have h := (scalar_nondec b W).trans (le_max_right (scalarWidthBound a W) _)
      exact ⟨max_le (rd.trans h) (bw.trans (le_max_right ..)),(bm.mono (le_max_right ..)).update (oneW.trans h)⟩

theorem scalar_image_width (t : Text) (xs : List (ℕ × ℤ)) {W : ℕ}
    (oneW : 1≤W) (pins : ∀ rz∈xs, bits rz.2≤W) :
    (scalarTrace t (registerImage xs)).2.width ≤ scalarWidthBound t W :=
  (scalar_width_bound t oneW (image_bound xs pins)).1

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
