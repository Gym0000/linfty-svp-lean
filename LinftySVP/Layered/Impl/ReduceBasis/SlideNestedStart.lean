import LinftySVP.Layered.Impl.ReduceBasis.SlideShortEnter
import LinftySVP.Layered.Impl.ReduceBasis.SlideIdentityFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideNested
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open private SlideShort.clearLow from LinftySVP.Layered.Impl.ReduceBasis.SlideShortOpening

def startArea (fp : ℕ) := Finset.Ico 4 257 ∪ {fp+12,fp+13,fp+17,fp+40,fp+41}
def initialized (fp : ℕ) :=
  [reg 3 fp,field fp 12 0,field fp 13 0,field fp 17 0,field fp 40 0,field fp 41 1]++SlideShort.low.regs

macro "inner_start_bounds" : tactic => `(tactic|
  (simp only [startArea,fieldWrites,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_Ico] at * <;> omega))
macro "inner_start_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> inner_start_bounds))
macro "inner_start_step " t:term : tactic => `(tactic|
  (apply $t; (· inner_start_reads); (· intro _ _; inner_start_bounds)))

/-- The entry resets untrusted low registers before the first spill. Only the
five designated parent fields are overwritten, including on a nested frame. -/
theorem enter (fp : ℕ) (hf : 257<fp) :
    PaidRule SlideCalls.enterNested (startArea fp) [reg 3 fp] (initialized fp) 26 := by
  apply SlideStraightCost.paid (ok := by rfl)
  apply beginRule
  apply advance SlideShort.clearLow
  · slide_read_sources
  · intro j hi; inner_start_bounds
  inner_start_step advance (setField fp 12 0 hf)
  inner_start_step advance (setField fp 13 0 hf)
  inner_start_step advance (setField fp 17 0 hf)
  inner_start_step advance (setField fp 40 0 hf)
  inner_start_step advance (setField fp 41 1 hf)
  exact finishRule (by inner_start_reads)

def debitText := SlideCalls.fee [SlideCalls.basisSize 0 1 2,SlideWorkspace.addSlot 50 50 19]
def debitTime {m d} (B : Mat m d) := 4+((Meter.matrix 0 1 2 0 B).timeBound+10)+29

macro "debit_bounds" : tactic => `(tactic|
  (simp only [feeWrites,meterWrites,ledgerWrites,fieldWrites,SlideDescriptors.bank,Finset.mem_union,
   Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at * <;> omega))
macro "debit_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; debit_bounds)
    | (apply park_plane; intro _ _ _; debit_bounds)))
macro "debit_sub" : tactic => `(tactic| (intro j hj; debit_bounds))
open private SlideMemory.meterPaid from LinftySVP.Layered.Impl.ReduceBasis.SlideMeterFee

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· debit_reads); (· debit_sub)))
/-- Read width(B) from the array, add the bit count produced by volume, and
record the start debit of this actual slide. -/
theorem debit {m d} (B : Mat m d) (fp bp b : ℕ) (hf : 257<fp) (room : Apart fp bp (2*(m*d))) :
    PaidRule debitText (feeWrites fp)
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp 2 bp,field fp 12 0,field fp 13 0,field fp 19 b,basis bp B]
      [field fp 12 (arithmeticFee (width B+b)),field fp 13 (width B+b)] (debitTime B) := by
  let x := Meter.matrix 0 1 2 bp B
  have bh := room.high
  have bf := room.separated
  change bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp at bf
  have data := SlideMemory.meterPaid x fp 0 hf bh
  have arg : x.amount=width B := rfl
  rw [arg,Nat.zero_add] at data
  let ctx := [reg 3 fp,field fp 0 m,field fp 1 d,field fp 2 bp,field fp 12 0,field fp 13 0,field fp 19 b,basis bp B]
  let before := Journal.entry ctx
  let J := before.write (fieldWrites fp 50) [field fp 50 0]
  let K := (J.write (meterWrites fp) [field fp 50 (width B)]).write (fieldWrites fp 50) [field fp 50 (width B+b)]
  have terms : Paid (seqs [x.text,SlideWorkspace.addSlot 50 50 19]) (feeWrites fp) J.At K.At (x.timeBound+(10+0)) := by
    stp advancePaid data
    stp advancePaid (SlideStraightCost.paid (addField fp 50 50 19 (width B) b hf) (ok := rfl))
    exact SlideStraightCost.paid (SlideSwitch.skip (feeWrites fp) K.At) rfl
  have charge := SlideStraightCost.paid (frameCharge fp (width B+b) 0 0 hf)
    (show SlideStraightCost.price (SlideWorkspace.charge 50 12 13)=some 29 from rfl)
  simp only [Nat.zero_add,Nat.zero_max] at charge
  have last : Paid (SlideWorkspace.charge 50 12 13) (feeWrites fp) K.At
      (SlideMemory.Known [field fp 12 (arithmeticFee (width B+b)),field fp 13 (width B+b)]) 29 := by
    apply SlideInstall.keepPaid charge (by debit_sub) _ (fun _ _ _ _ h => h)
    intro u h; exact Journal.read h (by debit_reads)
  have init := SlideStraightCost.paid (setField fp 50 0 hf) (show SlideStraightCost.price (SlideWorkspace.set 50 0)=some 4 from rfl)
  have ready : Paid (SlideWorkspace.set 50 0) (feeWrites fp) before.At J.At 4 := by
    apply SlideInstall.keepPaid init (by debit_sub) _ (fun _ _ h fr out => Journal.record h fr out)
    intro u h; exact Journal.read h (by debit_reads)
  exact (ready.seq (terms.seq last)).widen (fun _ h _ hit => known_of_mem h hit) (fun _ => id) (by
    simp only [x,debitTime,Meter.timeBound]; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideNested
