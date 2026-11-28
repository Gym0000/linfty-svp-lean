import LinftySVP.Layered.Impl.ReduceBasis.UniformBasicTail
import LinftySVP.Layered.Impl.ReduceBasis.MVExactUniformTailV3

/-! Public resource interface for the fixed `Pick.prepared` text. The rank
kernel sees its own placement and the transformed basis. The saved parent
frame, directory and call count are carried through its execution. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis
open Algorithm Structured Kit ArrayKernel C5 MV

/-- Both functions are implementation data supplied once for all placements.
The intrinsic operand allowance is independent of addresses. -/
structure UniformPreparedResources where
  budget : ∀ {m d : ℕ}, ℕ → Mat m d → Budget
  words : ∀ {m d : ℕ}, Mat m d → ℕ

def preparedTop (fp m d : ℕ) : ℕ := Rank.limit (Mapped.preparedBase fp d) m d

/-- The existing selection loop borrows either zero or one of these facets. -/
noncomputable def preparedPointerLimit {m d} (fp : ℕ) (C : Mat m d) : ℕ :=
  Rank.savedAt (Mapped.preparedBase fp d) m d + (rankFacets d C).out.length*d + 1

theorem preparedPointerLimit_le {m d} (fp : ℕ) (C : Mat m d) :
    preparedPointerLimit fp C ≤ preparedTop fp m d := by
  let t := Mapped.preparedBase fp d
  have cap := Nat.mul_le_mul_right d (Rank.rank_size C)
  have pos : 0 < (2 : ℕ)^d := by positivity
  apply le_trans _ (le_max_right _ _ : _ ≤ Rank.limit t m d)
  dsimp only [preparedPointerLimit, Rank.savedAt, Layer.scratch, Filter.footprint, t] at *
  omega

noncomputable def UniformPreparedResources.atFrame (R : UniformPreparedResources)
    {m d} (B : Mat m d) (s : Run (Change d)) (fp : ℕ) : Budget :=
  R.budget (Mapped.preparedBase fp d) (applyChange B s.out)

/-- The same explicit budget pays for every fitting window and every memory
completion. Its height, operand allowance and borrowed-pointer limit are
available independently of the execution witness. -/
structure UniformPreparedSpec (R : UniformPreparedResources) {m d} (B : Mat m d)
    (s : Run (Change d)) (fp up dir n limit : ℕ) : Prop where
  limit_le : limit ≤ preparedTop fp m d
  top_le : (R.atFrame B s fp).top ≤ preparedTop fp m d
  width_le : (R.atFrame B s fp).width ≤
    R.words (applyChange B s.out) + addressBits (preparedTop fp m d) + 2
  run : ∀ w, (R.atFrame B s fp).fits w → ∀ u, Exact.PreparedInput B s fp up dir n u →
    ∃ v k, Steps w Pick.prepared u v k ∧ k ≤ (R.atFrame B s fp).steps ∧
      SameOutside (Mapped.tailWrites fp m d) u v ∧ UniformMappedTail.Input B s fp up dir n limit v

namespace UniformPreparedSpec

theorem toBasic {R m d} {B : Mat m d} {p limit : ℕ}
    (h : UniformPreparedSpec R B (lll B) (Mapped.frame p m d)
      (LLL.uBase (BasicPreparation.scratch p m d) m d) 0 0 limit) :
    UniformBasicTail.Prepared p B limit :=
  ⟨_, h.run⟩

theorem toTailPrepared {R m d B s fp up dir n limit}
    (h : @UniformPreparedSpec R m d B s fp up dir n limit) :
    Exact.TailPrepared B s fp up dir n limit :=
  ⟨_, h.run⟩

/-- Kernel owner's delivery: a single resource family and an input-determined
pointer limit for all transforms and all physically separated saved frames. -/
def Endpoint (R : UniformPreparedResources) : Prop :=
  ∀ {m d} (B : Mat m d) (s : Run (Change d)) (fp up dir n : ℕ),
    257 < up → up + 2*(d*d) ≤ fp →
    UniformPreparedSpec R B s fp up dir n (preparedPointerLimit fp (applyChange B s.out))

theorem Endpoint.basic {R} (kernel : Endpoint R) {m d} (p : ℕ) (B : Mat m d)
    (high : 257 < p) :
    UniformBasicTail.Prepared p B
      (preparedPointerLimit (Mapped.frame p m d) (applyChange B (lll B).out)) := by
  have room := Mapped.basicRoom p m d high
  exact (kernel B (lll B) _ _ 0 0 room.uHigh room.changeEnd).toBasic

theorem Endpoint.exact {R} (kernel : Endpoint R) {m d} (B : Mat m d) (fp up dir : ℕ)
    (high : 257 < up) (sep : up + 2*(d*d) ≤ fp) :
    Exact.TailPrepared B (conditioner B) fp up dir (conditioner B).calls.length
      (preparedPointerLimit fp (applyChange B (conditioner B).out)) :=
  (kernel B (conditioner B) fp up dir _ high sep).toTailPrepared

/-- The basis read by `Height.code` on each representative layer has rank
`r+1`. Its square loop therefore initializes the operand of the division. -/
theorem height_rank {m r p stride} {B : Mat m (r+1)} {u : Memory}
    (mat : BasisAt B p stride u) : 1 ≤ u MV.rank.val := by
  rw [mat.columns]
  omega

end UniformPreparedSpec
end LinftySVP.Layered.Main.Impl.ReduceBasis
