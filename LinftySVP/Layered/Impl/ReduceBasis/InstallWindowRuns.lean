import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowProjection
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowTransfer

/-! Public-window execution through the installed projected suffix.
The remaining meter and final numerical execution premises are explicit;
neither one is asserted by an existential-budget theorem. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (Known)
open SlideInstall

def CompactState {m d} (args : SlidePort.Args m d) (fp : ℕ) (v : Memory) : Prop :=
  SlideFrame.At fp ((SlideFrame.actions allocations).eval (SlidePort.fields fp args .install)) v ∧
    Data (SlideWire.word args.basis) (SlidePort.basisBase fp) v ∧
    Data args.coeff (SlidePort.coeffBase fp m d) v ∧
    Columns.Stored v (SlidePort.scratchBase fp args .install) (C5.completion args.coeff)

theorem prefix_reachable {a : Main.Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (fp : ℕ) (hp : 257 < fp) (w : Window)
    (fit : (Top.installBudget4 a fp (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out).fits w) :
    let args := Top.installArgs (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out
    Runs w prefixCode (Represents (ArrayAudit.facts (SlidePort.seed fp args .install))) (CompactState args fp) := by
  intro args
  have room := geometry a fp (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out hp le_rfl (Nat.sub_le ..) w fit
  exact prefixRun w args fp hp room.1 room.2.1 room.2.2.1 room.2.2.2.1
    ((completion_width reach j).trans (std_fit fit))

theorem dense_reachable {a : Main.Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (fp : ℕ) (hp : 257 < fp) (w : Window)
    (fit : (Top.installBudget4 a fp (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out).fits w) :
    let args := Top.installArgs (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out
    Runs w (seqs denseTexts) (Represents (ArrayAudit.facts (SlidePort.seed fp args .install))) (Known (active args fp)) := by
  intro args
  apply recover (SlideMemory.uniformPaid (denseActive args fp hp))
  let d := a.n-j.val
  let sp := SlidePort.scratchBase fp args .install
  have room := geometry a fp (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out hp le_rfl (Nat.sub_le ..) w fit
  obtain ⟨fb,bz,zo,oc⟩ := seedRoom args fp
  have outEnd : sp+d*d+2*(d*d) ≤ w.hi := by
    have h := room.2.2.2.1
    change bufferStart sp a.n d < w.hi at h
    dsimp only [bufferStart] at h
    omega
  have srcHi : sp < w.hi := by
    have h := room.2.2.2.1
    change bufferStart sp a.n d < w.hi at h
    dsimp only [bufferStart] at h
    omega
  have dstHi : sp+d*d < w.hi := by
    have h := room.2.2.2.1
    change bufferStart sp a.n d < w.hi at h
    dsimp only [bufferStart] at h
    omega
  have wide := Widths.int_entry_word (C5.completion args.coeff)
    (Widths.std (Widths.install_matrices reach j).completion (by decide))
  have transfer := compactFrame w (C5.completion args.coeff) fp sp (sp+d*d) hp room.1 (by (dsimp only [sp]; omega)) (by omega)
    le_rfl room.2.2.1 srcHi dstHi outEnd (fun i j => (wide i j).trans (std_fit fit))
  have adapted := transfer.weaken (P' := CompactState args fp) (by
    intro u h
    have adr := addresses (h := SlidePort.fields fp args .install) a.n d sp rfl rfl rfl
    refine ⟨⟨h.1.pointer,h.1.values _ _ adr.2.1,h.1.values _ _ adr.2.1,
      h.1.values _ _ adr.2.2.2.2.1⟩,h.1.values _ _ adr.2.2.2.2.2.1,?_⟩
    exact SlideTransfer.compactData _ _ _ h.2.2.2) (fun _ h => h)
  exact (Runs.before (setupTexts++[Completion.code]) _ (prefix_reachable reach j fp hp w fit) (adapted.seq (skip w _))).safety

/-- This entire prefix runs for every completion of the canonical seed,
using only the explicit public budget and mathematical reachability. -/
theorem projected_reachable {a : Main.Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (fp : ℕ) (hp : 257 < fp) (w : Window)
    (fit : (Top.installBudget4 a fp (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out).fits w) :
    let args := Top.installArgs (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out
    Runs w (seqs (denseTexts++projectionTexts))
      (Represents (ArrayAudit.facts (SlidePort.seed fp args .install))) (Known (projected args fp)) :=
  Runs.before denseTexts _ (dense_reachable reach j fp hp w fit) (project_reachable reach j fp hp w fit)

/-- Outstanding safety of the five width meters and the actual debit store. -/
def MeterSafety4 : Prop :=
  ∀ (a : Main.Input) (A : RationalBasis a.n), Top.ReachableRequest a A → ∀ j : Fin a.n,
    ∀ fp, 257 < fp → ∀ w,
      (Top.installBudget4 a fp (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out).fits w →
      let args := Top.installArgs (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out
      Safety w meterText (Known (projected args fp))

/-- Outstanding safety of the original LLL, embed/combine and tidy callers,
starting with the actually initialized post-meter journal. -/
def FinishSafety4 : Prop :=
  ∀ (a : Main.Input) (A : RationalBasis a.n), Top.ReachableRequest a A → ∀ j : Fin a.n,
    ∀ fp, 257 < fp → ∀ w,
      (Top.installBudget4 a fp (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out).fits w →
      let args := Top.installArgs (Top.roundBlock A j) (selectCoeff (Top.roundBlock A j)).out
      Safety w (seqs finishTexts) (afterMeter args fp).At

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps InstallWindow

/-- Exact remaining premises after the public allocation, completion,
transfer, multiplication and projection have been implemented. -/
theorem installWindowRuns4_of_stageSafety (meter : MeterSafety4) (last : FinishSafety4) : InstallWindowRuns4 := by
  intro a A reach j fp hp w fit
  let args := installArgs (roundBlock A j) (selectCoeff (roundBlock A j)).out
  have middle := recover (SlideMemory.uniformPaid (SlideInstall.paidMeter args fp hp))
    (meter a A reach j fp hp w fit)
  have finalRun := recover (SlideInstall.finish args fp hp) (last a A reach j fp hp w fit)
  exact (Runs.before (SlideInstall.denseTexts++SlideInstall.projectionTexts) _ (projected_reachable reach j fp hp w fit) (middle.seq finalRun)).safety

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
