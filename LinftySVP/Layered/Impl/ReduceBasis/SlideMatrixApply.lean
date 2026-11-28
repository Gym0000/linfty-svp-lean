import LinftySVP.Layered.Impl.ReduceBasis.SlideMemoryReads

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

-- Membership follows the proved sequence of writes. A read may cross an
-- intervening write only after its full address interval has been separated.
macro "slide_intervals" : tactic => `(tactic|
  simp only [applyArea,copyWrites,fieldWrites,SlideDescriptors.bank,LLL.owned,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,Finset.mem_Icc] at * <;> omega)
macro "slide_park" : tactic => `(tactic|
  first
  | (apply (park_scalar ..).mpr; slide_intervals)
  | (apply park_plane; intro _ _ _; slide_intervals))
macro "slide_reads" : tactic => `(tactic| (slide_read_sources; all_goals slide_park))
macro "slide_step " t:term : tactic => `(tactic|
  (apply $t; (· slide_reads); (· intro _ _; slide_intervals)))
macro "slide_fixed_step " t:term : tactic => `(tactic| (apply $t; (· slide_reads); (· decide)))

def applyInputs {m d} (a : MatrixRoom m d) (ms ds bs us os : ℕ) (B : Mat m d) (U : Change d) :=
  [reg 3 a.fp,field a.fp ms m,field a.fp ds d,field a.fp bs a.b,field a.fp us a.u,
    field a.fp os a.out,field a.fp 11 a.p,basis a.b B,change a.u U]

/-- Actual caller of SlideApply, including both descriptor setups, all three
copies and the transposed change layout, even with the output below the frame. -/
theorem applyFrame {m d} (a : MatrixRoom m d) (ms ds bs us os : ℕ)
    (hm : ms<42) (hd : ds<42) (hb : bs<42) (hu : us<42) (ho : os<42)
    (B : Mat m d) (U : Change d) :
    Rule (SlideMatrices.applyChange ms ds bs us os) (applyArea a) (applyInputs a ms ds bs us os B U)
      [basis a.out (applyChange B U)] := by
  have hf := a.high
  have fpEnd := a.frameEnd
  have bHigh := a.basisFrame.high
  have uHigh := a.changeFrame.high
  have outHigh := a.outFrame.high
  have bFrame := a.basisFrame.separated
  have uFrame := a.changeFrame.separated
  have bEnd := a.basisEnd
  have uEnd := a.changeEnd
  have oEnd := a.outEnd
  obtain ⟨pEnd,rEnd,auxEnd⟩ := numericalRoom a.p m d
  change a.fp+96 ≤ a.p at fpEnd
  change a.b+2*(m*d) ≤ a.fp ∨ a.fp+96 ≤ a.b at bFrame
  change a.u+2*(d*d) ≤ a.fp ∨ a.fp+96 ≤ a.u at uFrame
  let up := LLL.uBase a.p m d
  let rp := SizePass.baseR a.p m d
  let extent := LLL.limit a.p m d
  change a.p+2*(m*d) ≤ rp at pEnd
  change rp+2*(m*d)=up at rEnd
  change up+2*(d*d) ≤ extent at auxEnd
  apply beginRule
  slide_step advance (applyLayout a.fp ms ds 11 m d a.p hf)
  slide_step advance (store a.fp 42 up 194 (by decide))
  slide_step advance (store a.fp 43 rp 173 (by decide))
  slide_step advance (copyPlane B a.fp ms ds bs 11 a.b a.p hf bHigh (by omega) (by omega) (by omega) (by decide) (Or.inr bEnd))
  slide_step advance (copyPlane (SlideWire.changeGrid U) a.fp ds ds us 42 a.u up hf uHigh (by omega) (by omega)
    (by omega) (by decide) (Or.inr (by omega)))
  slide_step advanceList (applyKernel B U a.fp ms ds 11 a.p hf (by omega))
  slide_step advance (copyPlane (applyChange B U) a.fp ms ds 43 os rp a.out hf (by omega) outHigh (by omega)
    (by decide) (by omega) (Or.inl (by omega)))
  exact finishRule (by slide_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
