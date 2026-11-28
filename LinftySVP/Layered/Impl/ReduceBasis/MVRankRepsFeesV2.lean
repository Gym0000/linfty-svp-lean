import LinftySVP.Layered.Impl.ReduceBasis.MVRankStageFeesV2

/-! The representatives stage of a rank step reduced to the representatives
program itself, on exactly the inputs that `layer_path` hands it. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
open Algorithm Structured Kit C5 ArrayKernel FasterSVP.GDD26
set_option maxRecDepth 12000

/-- The remaining fee obligation of the dense basic text: on every rank
entry that the rank loop produces, `Layer.representatives` takes at most its
model work plus the first clear and empty scan of the new table. -/
def RepsFees {m d} (B : Mat m d) (p : ℕ) : Prop :=
  ∀ (r : ℕ) (more : r<d) (a : Memory),
    Layer.Base (subbasis B (r+1) more) (prefixResult B r more.le).out p (2*d) (savedAt p m d) (workAt p m d) a →
    a arena.val=(workAt p m d : ℤ) → ∀ ops pk : ℕ, Ledger a ops pk →
    Executed.count Layer.representatives a ≤
      (C5.representatives (subbasis B (r+1) more) (prefixResult B r more.le).out).work+SlideOracleV2.initialScans (r+1)

theorem stages_of_reps {m d} (B : Mat m d) (p : ℕ) (reps : RepsFees B p) : StageFees B p := by
  intro r more v h ops pk cash
  have dim := more.le
  let C := subbasis B (r+1) more
  let V := (prefixResult B r more.le).out
  let sv := savedAt p m d
  let w := workAt p m d
  have hp := h.raw.high
  have sH : 257< sv := by dsimp [sv,savedAt]; omega
  have early : sv≤w := Nat.le_add_right ..
  have oldSize : V.length*r≤2*2^d*d := by
    have pow : 2^r≤(2 : ℕ)^d := Nat.pow_le_pow_right (by decide) dim
    have cap : V.length≤2*2^r := rank_size (subbasis B r dim)
    gcongr <;> omega
  let os : Ops := [inc rank,mov arena work]
  let a := evalBlock os v
  have first := Physical.blockRun os v (by simp [os,inc,mov,Named.Op.lower])
  have va := evalBlock_frame (ops := os) (m := v) (d := ({161,168} : Finset ℕ)) (by
    simp [os,rank,arena,inc,mov,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have raw := h.raw.keep (va.mono ((show ({161,168} : Finset ℕ)⊆stepRegs by decide).trans Finset.subset_union_left))
  have rankV : v 161=(r : ℤ) := h.rank
  have workV : v 242=(w : ℤ) := h.arena
  have oneV : v 45=1 := h.lit.2.1
  have zeroV : v 44=0 := h.lit.1
  have now : a rank.val=((r+1 : ℕ) : ℤ) ∧ a arena.val=(w : ℤ) := by
    simp [a,os,rank,arena,work,inc,mov,one,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rankV,workV,oneV,zeroV]
  have mat : BasisAt C p (2*d) a := ⟨(va _ (by decide)).trans h.rows,now.1,(va _ (by decide)).trans h.basis,
    (va _ (by decide)).trans h.stride,hp,fun i j => raw.cells i ⟨j.val,j.isLt.trans_le more⟩⟩
  have before (i : Fin m) (j : Fin (r+1)) : p+i.val*(2*d)+2*j.val+1< sv := matrix_before p i (⟨j.val,j.isLt.trans_le more⟩ : Fin d)
  have input : Layer.Base C V p (2*d) sv w a :=
    ⟨⟨hp,sH,sH.trans_le early,fun i j => (before i j).trans_le early,by dsimp [w,workAt,sv]; omega,mat.cell,
      h.packed.keep va (by intro k hit; have lo := (Finset.mem_Ico.mp hit).1; change sv≤k at lo; simp; omega)⟩,
      mat,(va _ (by decide)).trans h.facets,(va _ (by decide)).trans h.count,
      local_literals (va.mono (by decide : ({161,168} : Finset ℕ)⊆locals 169)) h.lit⟩
  have cashA := cash.keep va (by decide) (by decide)
  obtain ⟨b,repsRun,_⟩ := Layer.reps_path input now.2 ops pk cashA
  have paid := reps r more a input now.2 ops pk cashA
  have setup := Physical.blockRun filterSetup b (by simp [filterSetup,mov,Named.Op.lower])
  change Executed.count (.seq (block os) (.seq Layer.representatives (.seq (block filterSetup) .skip))) v ≤ _
  rw [Executed.seq first (repsRun.seq (setup.seq (Physical.skip _))),Executed.seq repsRun (setup.seq (Physical.skip _)),
    Executed.seq setup (Physical.skip _),Executed.skip,Executed.block os v (by simp [os,inc,mov,Named.Op.lower]),
    Executed.block filterSetup b (by simp [filterSetup,mov,Named.Op.lower])]
  change 2+(Executed.count Layer.representatives a+(4+0)) ≤ _
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit ArrayKernel C5 MV

/-- `BasicResources` reduced to the tail envelope and the representatives
fees of the prepared basis. -/
theorem basicResources_of_reps
    (tails : ∀ {m d} (p : ℕ) (B : Mat m d), Admissible B → 257<p → TailEnvelope p B)
    (reps : ∀ {m d} (p : ℕ) (B : Mat m d), Admissible B → 257<p →
      Rank.RepsFees (applyChange B (lll B).out) (Mapped.preparedBase (Mapped.frame p m d) d)) : BasicResources :=
  basicResources_of_stages tails (fun p B ad hp => Rank.stages_of_reps _ _ (reps p B ad hp))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
