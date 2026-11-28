import LinftySVP.Layered.Impl.ReduceBasis.InstallPublic4
import LinftySVP.Layered.Impl.ReduceBasis.TopPublicDirect

/-! The whole install caller in one public window. The only execution
premise is the install child's public rule, with its actual fee retained. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (Slice Known Journal reg field scalar change basis)

theorem advanceListP4 {w xs rest D E needs outputs j Q f g}
    (r : PRule w (seqs xs) D needs outputs f) (read : Journal.Reads j needs) (inc : D ⊆ E)
    (next : PFrag w rest E (Journal.At (j.write D outputs)) Q g) :
    PFrag w (SlideLink.before xs rest) E j.At Q (f+g) := by
  intro u h
  obtain ⟨v,k,st,bd,fr,out⟩ := advanceP r read inc next u h
  exact ⟨v,k,SlideLink.steps xs rest st,bd,fr,out⟩

/-- Concrete layout conditions for the caller; independent of child work. -/
structure InstallRoom4 (w : Window) (fp cp src zp m d : ℕ) : Prop where
  high : 257<fp
  frameEnd : fp+96 ≤ cp
  sourceLow : fp+96 ≤ src
  sourceEnd : src+2*(m*d) ≤ cp
  coeffLow : fp+96 ≤ zp
  coeffEnd : zp+d ≤ cp
  childEnd : cp+96+2*(m*d)+4*(d*d)+d < w.hi
  rows : m < w.hi
  cols : d < w.hi
  rowSize : 2*m+1 < w.hi
  product : (2*m+1)*d < w.hi

macro "chain4_bounds" : tactic => `(tactic|
  (simp only [installArea,childLayoutArea4,copyPlaneArea4,childFrameArea,SlideCopy.area,
    SlideCopy.ctr,SlideCount.scratch,Port.reg,show ctl=256 from rfl,SlideMemory.copyWrites,SlideMemory.fieldWrites,
    SlideDescriptors.bank,SlideCalls.rows,suffixRank,projection,childBasis,childChange,childCoeff,
    childOut,childDesc,childData,childScratch,historyCount,blockLen,Top.coeff,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at * <;>
    omega))
macro "chain4_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (SlideMemory.park_scalar ..).mpr; chain4_bounds)
    | (apply SlideMemory.park_plane; intro _ _ _; chain4_bounds)
    | (apply SlideMemory.parkCoeff; intro _ _ _; chain4_bounds)))
macro "chain4_writes" : tactic => `(tactic| (intro i h; chain4_bounds))

def installCallNeeds4 {m d} (fp cp : ℕ) (M : Mat m d) (z : Coeff d) : List Slice :=
  childFrameNeeds4 fp cp (installSlotValue cp M z) ++
  [reg 1 257,reg 257 fp,basis (SlidePort.basisBase cp) M,SlideMemory.coeff (SlidePort.coeffBase cp m d) z]

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advanceP $t; (· chain4_reads); (· chain4_writes)))
theorem installCallP4 {m d} (w : Window) (M : Mat m d) (z : Coeff d) (fp cp top fee : ℕ)
    (hf : 257<fp) (sep : fp+96 ≤ cp) (hc : cp+96 ≤ w.hi)
    (values : ∀ f∈frameFields, installSlotValue cp M z f.2 < w.hi)
    (child : PRule w SlideProgram.install (Finset.Ico 3 257 ∪ Finset.Ico cp top)
      (childSeedSlices cp M z) [change (SlidePort.outputBase cp m d) (C5.install M z).out] fee)
    (outHi : cp+96 ≤ SlidePort.outputBase cp m d) (endHi : cp+96 ≤ top) :
    PRule w (childCall SlideProgram.install) (Finset.Ico 3 257 ∪ Finset.Ico cp top)
      (installCallNeeds4 fp cp M z) [reg 3 fp,change (SlidePort.outputBase cp m d) (C5.install M z).out]
      (childFrameFee+fee+1) := by
  have basisHi : cp+96 ≤ SlidePort.basisBase cp := le_rfl
  have coeffHi : cp+96 ≤ SlidePort.coeffBase cp m d := by
    unfold SlidePort.coeffBase SlidePort.changeBase SlidePort.basisBase SlideCalls.frameWords
    omega
  have slots : ∀ f∈frameFields, fp+f.2<w.hi := by
    intro f h
    have hh : frameFields.all (fun f => decide (f.2<96)) := by decide
    have := of_decide_eq_true (List.all_eq_true.mp hh f h)
    omega
  change PRule w (SlideLink.before childFrameTexts (seqs [SlideProgram.install,rootAgain])) _ _ _ _
  apply beginP
  refine PFrag.fee (f := childFrameFee+(fee+(1+0))) ?_ (by omega)
  apply advanceListP4 (childFrameExactP w fp cp (installSlotValue cp M z) hf sep (by omega) hc values slots)
  · chain4_reads
  · chain4_writes
  apply advanceP child
  · chain4_reads
  · exact Finset.Subset.refl _
  adv (reloadP w fp hf (by omega))
  exact finishP (by chain4_reads)

theorem fullInstallP_of_child4 {m d} (w : Window) (M : Mat m d) (z : Coeff d) (fp cp src zp top fee : ℕ)
    (room : InstallRoom4 w fp cp src zp m d) (topHi : top ≤ w.hi) (topLo : SlidePort.coeffBase cp m d+d ≤ top)
    (wideB : ∀ i, bits (SlideWire.word M i) ≤ (w.env 0).width)
    (wideZ : ∀ i, bits (z i) ≤ (w.env 0).width)
    (child : PRule w SlideProgram.install (Finset.Ico 3 257 ∪ Finset.Ico cp top)
      (childSeedSlices cp M z) [change (SlidePort.outputBase cp m d) (C5.install M z).out] fee) :
    PRule w installChange (installArea fp cp top) (installInputs M z fp cp src zp)
      [reg 3 fp,field fp 29 (SlidePort.outputBase cp m d),
        change (SlidePort.outputBase cp m d) (C5.install M z).out] (callerFrameFee m d+fee) := by
  obtain ⟨hf,sep,srcLo,srcEnd,zLo,zEnd,childEnd,hm,hd,hsize,hprod⟩ := room
  have offsets : SlidePort.basisBase cp=cp+96 ∧
      SlidePort.coeffBase cp m d=cp+96+2*(m*d)+2*(d*d) ∧
      SlidePort.outputBase cp m d=cp+96+2*(m*d)+2*(d*d)+d ∧
      SlidePort.descBase cp m d=cp+96+2*(m*d)+4*(d*d)+d := by
    refine ⟨rfl,?_,?_,?_⟩
    · simp only [SlidePort.coeffBase,SlidePort.changeBase,SlidePort.basisBase,SlideCalls.frameWords] <;> ring
    · simp only [SlidePort.outputBase,SlidePort.coeffBase,SlidePort.changeBase,SlidePort.basisBase,SlideCalls.frameWords] <;> ring
    · rw [← childDescVal_eq]; unfold childDescVal; ring
  obtain ⟨bEq,zEq,oEq,dEq⟩ := offsets
  have vals : ∀ f∈frameFields, installSlotValue cp M z f.2 < w.hi := by
    intro f hit
    simp only [frameFields,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [SlideCalls.rows,SlideCalls.zeroSlot,suffixRank,childBasis,childChange,childCoeff,childOut,childDesc,childData,childScratch,blockLen,installSlotValue,SlidePort.scratchBase,SlidePort.dataBase,SlidePort.Entry.slots,
      installArgs,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,bEq,zEq,oEq,dEq,SlidePort.changeBase] <;> omega
  have lay := childLayoutExactP w fp cp w.hi m d M src hf sep (by omega) (by omega) le_rfl
    (by omega) (by omega) hsize (by omega) (by simpa only [two_mul] using hprod)
    (by omega) (by omega) (by omega) (by omega) (by omega) hm hd wideB
  rw [childBasisVal_eq,childChangeVal_eq,childCoeffVal_eq,childOutVal_eq,childDescVal_eq] at lay
  have cpRule := fromSlotsP w z fp 18 20 28 zp (SlidePort.coeffBase cp m d)
    (by omega) hf (by omega) (by omega) (by omega) hd (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by omega)) (by omega) (by omega) wideZ
  change PRule w _ _
    [reg 3 fp,field fp 18 d,field fp 20 zp,field fp 28 (SlidePort.coeffBase cp m d),SlideMemory.coeff zp z]
    [SlideMemory.coeff (SlidePort.coeffBase cp m d) z] _ at cpRule
  have call := installCallP4 w M z fp cp top fee hf sep (by omega) vals child (by omega) (by omega)
  simp only [installCallNeeds4,childFrameNeeds4,installSlotValue,SlidePort.scratchBase,
    SlidePort.dataBase,SlidePort.Entry.slots,Nat.zero_mul,Nat.mul_zero,Nat.add_zero] at call
  unfold installChange
  apply beginP
  refine PFrag.fee (f := 4+(4+(childLayoutFee m d+((9+(2+(d*(4+6)+3)))+(childFrameFee+fee+1+0)))))
    ?_ (by unfold callerFrameFee installFrameFee; omega)
  adv (setP w fp 35 0 hf (by omega) (by omega))
  adv (setP w fp 34 0 hf (by omega) (by omega))
  adv lay
  adv cpRule
  adv call
  exact finishP (by chain4_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
