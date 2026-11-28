import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSpec
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPick
import LinftySVP.Layered.Impl.ReduceBasis.MVBasicHeapPageV2

/-! A rank-seed resource proof suffices for arbitrary saved parent frames.
The selected-vector pointer bound and the mapped postcondition follow from
the actual deterministic return. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis
open Algorithm Structured Kit ArrayKernel C5 MV UniformPreparedPick
open ArrayAudit (facts)
set_option maxRecDepth 12000

/-- A concrete budget constructor for the kernel owner. -/
def UniformPreparedResources.ofBounds (steps : ∀ {m d}, ℕ → Mat m d → ℕ)
    (words : ∀ {m d}, Mat m d → ℕ) : UniformPreparedResources where
  budget := fun {m d} t C =>
    ⟨steps t C, Rank.limit t m d, words C + addressBits (Rank.limit t m d) + 2⟩
  words := words

namespace UniformPreparedSpec

/-- The same matrix-size cap works at an arbitrary mapped frame, including
the frame selected after a nonempty conditioner history. -/
theorem preparedTop_le (fp m d : ℕ) :
    preparedTop fp m d ≤ fp + 64*2^d*(m+d+2)^2 := by
  have below : fp ≤ Mapped.frame fp m d := by
    simp only [Mapped.frame, BasicPreparation.scratch, LLL.limit, LLL.cacheBase, LLL.vBase,
      LLL.uBase, SizePass.limit, SizePass.baseR, SizePass.baseU, SizePass.baseC,
      Gram.limit, Gram.baseT, Gram.baseQ, Gram.baseV, Gram.baseS, Gram.baseG]
    omega
  apply le_trans _ (SlideOracleV2.basic_heap_bound fp m d)
  change preparedTop fp m d ≤ preparedTop (Mapped.frame fp m d) m d
  unfold preparedTop Mapped.preparedBase Mapped.answerBase Rank.limit
  apply max_le_max
  · apply Rank.layer_top_mono _ le_rfl le_rfl
    gcongr
  · unfold Layer.scratch
    gcongr

theorem relative_bounds {R m d B s fp up dir n limit}
    (h : @UniformPreparedSpec R m d B s fp up dir n limit) :
    let top := fp + 64*2^d*(m+d+2)^2
    (R.atFrame B s fp).top ≤ top ∧ limit ≤ top ∧
      (R.atFrame B s fp).width ≤ R.words (applyChange B s.out) + addressBits top + 2 := by
  intro top
  have room := preparedTop_le fp m d
  exact ⟨h.top_le.trans room, h.limit_le.trans room,
    h.width_le.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.size_le_size room) _) _)⟩

/-- The actual selection always borrows zero or a slot of the rank result.
This bound applies on the return of any fitting execution of the full text. -/
theorem winner_bounded {m d t w u v k} (C : Mat m d) (mat : BasisAt C t (2*d) u)
    (arena : u MV.arena.val = (Rank.savedAt t m d : ℤ)) (path : Steps w Pick.prepared u v k) :
    ∃ sp < Rank.savedAt t m d + (rankFacets d C).out.length*d + 1, v 146 = (sp : ℤ) := by
  let sv := Rank.savedAt t m d
  let f := rankFacets d C
  have high : 257 < sv := by have := mat.above; dsimp [sv, Rank.savedAt]; omega
  obtain ⟨_,_,boot,start,init,lit,cash⟩ := Face.init_path u
  obtain ⟨c,rankRun,_,_,_,packed,billed,matC,litC,facets,count⟩ :=
    Rank.body_path Filter.body_correct C (mat.keepBank init (by decide) (by decide)) lit
      ((init _ (by decide)).trans arena) 0 0 cash
  obtain ⟨e,meter,frame,width⟩ := basisWidth_path C t (2*d) c matC litC
  have input : PickIn C f.out t (2*d) sv e := by
    refine ⟨matC.keepBank frame (by decide) (by decide), width,
      local_literals (frame.mono (by decide : widthWrites ⊆ locals 153)) litC,
      (frame _ (by decide)).trans facets, (frame _ (by decide)).trans count, packed.keep frame ?_⟩
    intro i hit written
    have lo := (Finset.mem_Ico.mp hit).1
    have hi := (Finset.mem_Ico.mp ((by decide : widthWrites ⊆ Face.bankArea) written)).2
    change sv ≤ i at lo
    omega
  obtain ⟨out,pick,_,bound,_⟩ := SlideMemory.PhysicalRule.uniform
    (bodyU C f.out t (2*d) sv high _ _) e ⟨input,billed.keep frame (by decide) (by decide)⟩
  have returned : Physical Pick.prepared u out :=
    boot.seq (start.seq ((rankRun.seq (meter.seq (pick.seq (Physical.skip _)))).seq (Physical.skip _)))
  rw [returned.memory path]
  rcases bound with zero | ⟨i,hi,ptr⟩
  · exact ⟨0, Nat.zero_lt_succ _, zero⟩
  · exact ⟨sv+i*d, Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.mul_le_mul_right d hi.le) sv), ptr⟩

/-- rb supplies the explicit bounds and steps on the rank seed alone.
Same-run semantics restore the saved transform, directory and count; the
resource proof has no parent-state or selected-vector premise. -/
theorem endpoint_of_kernel (R : UniformPreparedResources)
    (bounds : ∀ {m d} (t : ℕ) (C : Mat m d), 257 < t →
      (R.budget t C).top ≤ Rank.limit t m d ∧
      (R.budget t C).width ≤ R.words C + addressBits (Rank.limit t m d) + 2)
    (kernel : ∀ {m d} (t : ℕ) (C : Mat m d), 257 < t → ∀ w, (R.budget t C).fits w →
      ∀ u, Represents (facts (Rank.seed t C)) u →
      ∃ v k, Steps w Pick.prepared u v k ∧ k ≤ (R.budget t C).steps) :
    Endpoint R := by
  intro m d B s fp up dir n high sep
  let t := Mapped.preparedBase fp d
  let C := applyChange B s.out
  have tEq : t = fp+2+3*d := rfl
  have ht : 257 < t := by omega
  obtain ⟨top,wide⟩ := bounds t C ht
  refine ⟨preparedPointerLimit_le fp C, top, wide, ?_⟩
  intro w fit u pre
  obtain ⟨v,k,run,fee⟩ := kernel t C ht w fit u pre.2
  obtain ⟨mat,arena⟩ := Rank.seeded t ht C pre.2
  obtain ⟨v₀,old,frame,ans,cash,width,dim,lit⟩ := Pick.prepared_return C u mat arena
  obtain rfl : v = v₀ := old.memory run
  have keep (i : ℕ) (hit : i ∈ Mapped.keptCells fp up d) : i ∉ Pick.preparedWrites t m d := by
    simp [Mapped.keptCells, Mapped.keptRegs, Pick.preparedWrites, Rank.inWindow, Rank.savedAt,
      show ctl = 256 from rfl] at *
    omega
  have cover : Pick.preparedWrites t m d ⊆ Mapped.tailWrites fp m d :=
    Finset.union_subset_union (by decide : Finset.Ico 10 249 ∪ {ctl} ⊆ Face.bankArea)
      (Finset.Ico_subset_Ico (by change fp ≤ t+2*m*d; omega) le_rfl)
  exact ⟨v,k,run,fee,frame.mono cover,⟨pre.1.keep frame keep,ans,cash,width,dim,lit⟩,
    winner_bounded C mat arena run⟩

end UniformPreparedSpec
end LinftySVP.Layered.Main.Impl.ReduceBasis
