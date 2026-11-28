import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedHeightV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSpec
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedReps
import LinftySVP.Layered.Impl.ReduceBasis.MVLayersWork
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedChild
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open ArrayAudit (facts)
set_option maxRecDepth 12000

theorem rankSeedTarget {m d t} (C : Mat m d) (hi : 257<t) {u : Memory}
    (entry : Represents (facts (Rank.seed t C)) u) : u target.val=0 := by
  apply entry 165 0
  exact (Plane.put_before _ _ _ (by omega : 165<t)).trans (by rfl)

/-- The preparation prefix preserves the caller's actual target up to save. -/
theorem heightAtPrepare {m r p s vp tb n : ℕ} {B : Mat m (r+1)} {V : List (Coeff r)} {a : Memory}
    (h : Layer.Base B V p s vp tb a) (ptr : a arena.val=(tb:ℤ)) (num : a Layer.capacity.val=(n:ℤ)) :
    let cp := Layer.scratch tb m (r+1) n
    let fields := max (max p.size s.size) (max (max vp.size V.length.size) (max cp.size (bits (a target.val))))
    ∃ b, Physical (seqs [Layer.layout,basisWidth,block [mov Layer.outerWidth wb,mov arena Layer.childArena]]) a b ∧
      BasisAt B p s b ∧ b arena.val=(cp:ℤ) ∧ Literals b ∧ SavedWidths fields b ∧
      b target.val=a target.val ∧ 1≤b rank.val := by
  intro cp fields
  let d := r+1
  obtain ⟨b,layout,ab,_,_,_,child⟩ := Layer.addressPath m d tb n a ptr h.mat.height h.mat.columns num h.literals
  have litB := local_literals (ab.mono (by decide : Layer.addressRegs⊆locals 214)) h.literals
  obtain ⟨c,meter,bc,width⟩ := basisWidth_path B p s b (h.mat.keepBank ab (by decide) (by decide)) litB
  let os : Ops := [mov Layer.outerWidth wb,mov arena Layer.childArena]
  let e := evalBlock os c
  have setup := Physical.blockRun os c (by simp [os,mov,Named.Op.lower])
  have ce := evalBlock_frame (ops := os) (m := c) (d := ({168,206}:Finset ℕ)) (by
    simp [os,mov,Layer.outerWidth,arena,wb,Layer.childArena,writesIn,Named.Op.lower,bank,Op.writeAddress])
  let D := Layer.addressRegs ∪ widthWrites ∪ ({168,206}:Finset ℕ)
  have ae : SameOutside D a e := ((ab.mono (by decide)).trans (bc.mono (by decide))).trans (ce.mono (by decide))
  have litC := local_literals (bc.mono (by decide : widthWrites ⊆ locals 153)) litB
  have childC : c 211=(cp:ℤ) := (bc _ (by decide)).trans child
  have area : e 168=(cp:ℤ) := by
    simp [e,os,Layer.outerWidth,Layer.childArena,wb,mov,arena,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,childC,litC.1]
  have mE := h.mat.keepBank ae (by decide) (by decide)
  have targetE := ae 165 (by decide)
  refine ⟨e,layout.seq (meter.seq (setup.seq (Physical.skip _))),mE,area,
    local_literals (ae.mono (by decide : D ⊆ locals 214)) h.literals,?_,targetE,UniformPreparedSpec.height_rank mE⟩
  intro j hit
  have first : e 164=(p:ℤ) := mE.first
  have pitch : e 162=(s:ℤ) := mE.pitch
  change bits (e j) ≤ max (max p.size s.size) (max (max vp.size V.length.size) (max cp.size (bits (a 165))))
  simp only [heightPorts,Finset.mem_insert,Finset.mem_singleton] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | (rw [first]; change p.size≤_; omega)
    | (rw [pitch]; change s.size≤_; omega)
    | (rw [((ae 166 (by decide)).trans h.facets)]; change vp.size≤_; omega)
    | (rw [((ae 167 (by decide)).trans h.count)]; change V.length.size≤_; omega)
    | (rw [area]; change cp.size≤_; omega)
    | (rw [targetE]; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
