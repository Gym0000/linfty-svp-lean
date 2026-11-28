import LinftySVP.Layered.Impl.ReduceBasis.SlideShortLayout

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory

def Layout.multiply {m d k qs} (l : Layout m d k qs) : MatrixRoom m d where
  fp := l.fp
  b := l.bp
  u := l.up
  out := l.cp
  p := l.work
  high := l.high
  frameEnd := by short_layout l
  basisFrame := ⟨by short_layout l,Or.inr l.basisStart⟩
  changeFrame := ⟨by short_layout l,Or.inr (by short_layout l)⟩
  outFrame := ⟨by short_layout l,Or.inr (by short_layout l)⟩
  basisEnd := by short_layout l
  changeEnd := by short_layout l
  outEnd := by short_layout l

def fixedFields {m d k qs} (l : Layout m d k qs) :=
  [field l.fp 0 m,field l.fp 1 d,field l.fp 2 l.bp,field l.fp 5 k,field l.fp 10 l.dst,
    field l.fp 11 l.work,field l.fp 18 l.up,field l.fp 19 l.cp,field l.fp 20 l.hp,field l.fp 40 0]
def sourceWords {m d k qs} (l : Layout m d k qs) (B : Mat m d) (U : Change d) :=
  fixedFields l++[basis l.bp B,change l.up U]
def projectTexts := [SlideMatrices.applyChange 0 1 2 18 19,SlideMatrices.blockMatrix 0 1 19 40 5 20]
def projectArea {m d k qs} (l : Layout m d k qs) :=
  applyArea l.multiply ∪ blockArea l.fp l.work m d k l.hp

theorem productPath {m d k qs} (l : Layout m d k qs) (B : Mat m d) (U : Change d) :
    Rule (SlideMatrices.applyChange 0 1 2 18 19) (applyArea l.multiply)
      (applyInputs l.multiply 0 1 2 18 19 B U) [basis l.cp (C5.applyChange B U)] :=
  applyFrame l.multiply 0 1 2 18 19 (by decide) (by decide) (by decide) (by decide) (by decide) B U

theorem projectionPath {m d k qs} (l : Layout m d k qs) (C : Mat m d) :
    Rule (SlideMatrices.blockMatrix 0 1 19 40 5 20) (blockArea l.fp l.work m d k l.hp)
      [reg 3 l.fp,field l.fp 0 m,field l.fp 1 d,field l.fp 19 l.cp,field l.fp 40 0,field l.fp 5 k,
       field l.fp 20 l.hp,field l.fp 11 l.work,basis l.cp C] [basis l.hp (C5.block C 0 k)] :=
  blockFrame C l.fp l.work l.cp l.hp 0 1 19 40 5 20 0 k l.high (by short_layout l)
    ⟨⟨by short_layout l,Or.inr (by short_layout l)⟩,by short_layout l⟩ ⟨⟨by short_layout l,Or.inr (by short_layout l)⟩,by short_layout l⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

noncomputable def projectionCharge {m d k qs} (l : Layout m d k qs) (B : Mat m d) (U : Change d) :=
  SlideBudget.actual (productPath l B U)+SlideBudget.actual (projectionPath l (C5.applyChange B U))

macro "short_project_bounds" l:ident : tactic => `(tactic|
  (simp only [projectArea,Layout.multiply,applyArea,blockArea,SlideDescriptors.bank,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at * <;> short_layout $l))
macro "short_project_reads" l:ident : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; short_project_bounds $l)
    | (apply park_plane; intro _ _ _; short_project_bounds $l)))

/-- Compute both actual matrices in the parent workspace. The two numerical
step ceilings are kept separately for pooling with the final arithmetic debit. -/
theorem project {m d k qs} (l : Layout m d k qs) (B : Mat m d) (U : Change d) :
    let C := C5.applyChange B U
    PaidRule (seqs projectTexts) (projectArea l) (reg 3 l.fp :: sourceWords l B U)
      [basis l.cp C,basis l.hp (C5.block C 0 k)] (projectionCharge l B U) := by
  intro C
  let mul := productPath l B U
  let blk := projectionPath l C
  change PaidRule _ _ _ _ (SlideBudget.actual mul+SlideBudget.actual blk)
  rw [←Nat.add_zero (SlideBudget.actual blk)]
  apply startPaid
  apply advancePaid ((SlideBudget.paid_iff mul _).mpr le_rfl)
  · short_project_reads l
  · exact Finset.subset_union_left
  apply advancePaid ((SlideBudget.paid_iff blk _).mpr le_rfl)
  · short_project_reads l
  · exact Finset.subset_union_right
  exact finishPaid (by short_project_reads l)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideShort
