import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitOutputAddressV8
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitEmbedAddressV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideMemory VisitRanges
attribute [local irreducible] chart

def installAddress (E : Finset ℕ) (u : Memory) : Instr → Prop
  | .load _ r => 258 ≤ u r
  | .store r _ => 258 ≤ u r ∧ (u r).toNat∈E
  | _ => True

private theorem embedOp : VisitRanges.program[5560]?=some (.load 142 140) := by decide +kernel
private theorem outputOp : VisitRanges.program[7875]?=some (.store 140 141) := by decide +kernel

theorem installHighAt {fp} (hi : 257<fp) {u : Memory} (entry : (chart 0).TrueAt fp u) {k z o}
    (reach : z∈(run VisitRanges.program k (⟨0,u,false,0,0⟩ : State)).support) (fetch : VisitRanges.program[z.pc]?=some o) :
    (∀ d p, o=.load d p → 258≤z.mem p) ∧ (∀ p d, o=.store p d → 258≤z.mem p) := by
  have facts := dataAt hi (atState hi entry reach) fetch
  refine ⟨?_,?_⟩
  · rintro d p rfl
    rcases facts with pc|high
    · rw [pc,embedOp] at fetch; cases fetch; exact embedAddress hi entry reach pc
    · exact high
  · rintro p d rfl
    rcases facts with ⟨n,_,_,_,_,eq⟩|big|⟨_,far⟩ <;> omega

theorem visitInstallAddresses {m r} (l : SlidePlacedInstall.Layout m r) (a : SlidePort.Args m r)
    (rp wp cnt : ℕ) (pos : 0<r) {u : Memory} (pre : Known (SlidePlacedInstall.inputs l a rp wp cnt) u) :
    AtSteps VisitRanges.program (Executed.count SlideProgram.install u) (⟨0,u,false,0,0⟩ : State) (installAddress (visitLentArea l)) := by
  intro j time z reached live o fetch
  have entry := entry_holds l a rp wp cnt pos pre
  have hi := installHighAt l.high entry reached fetch
  cases o <;> try trivial
  case load d ptr => exact hi.1 d ptr rfl
  case store ptr val =>
    refine ⟨hi.2 ptr val rfl,?_⟩
    have bound := visitStoreFootprint l a rp wp cnt u pre j time z (by simpa only [VisitRanges.program] using reached) live (.store ptr val)
      (by simpa only [VisitRanges.program] using fetch) ptr val rfl
    have b := l.basisEnd; have c := l.coeffEnd; have cHi := l.coeffHigh
    rcases dataAt l.high (atState l.high entry reached) fetch with ⟨n,lt,_,_,_,eq⟩|tall|⟨site,_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr (by omega))))
    · rcases bound with h|h|h|h
      · exact h
      · omega
      all_goals simp only [Finset.mem_Ico] at h; omega
    · rw [site,outputOp] at fetch; cases fetch
      exact Finset.mem_union_right _ (outputAddress l a rp wp cnt pos pre reached site)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
