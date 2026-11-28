import LinftySVP.Layered.Impl.Terminal.DirectoryPivot
import LinftySVP.Layered.Impl.Terminal.DenominatorScan

/-! On a paid first return the two phase tests in terminalReport are both
false. Recompute the spill pointer, select the pivot and clear denominators
before the first determinant, preserving the original packet and live slots. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory
open Algorithm Structured Model Kit
open private Machine.clearDen Machine.determinant from LinftySVP.Layered.Impl.Terminal.Index

def firstParts : List Text := pivotParts ++ [Machine.clearDen]
def restParts : List Text := [Machine.set 180 0,Machine.determinant,
  block (Machine.saveSlot Machine.Slot.denominator 63 ++ [.sub 183 Machine.zero 184]),
  .ifPos 183 (.atom (.sub 183 Machine.zero 182)) (.atom (Machine.mov 183 182)),
  block (Machine.saveSlot Machine.Slot.numeratorScale 183 ++ Machine.loadSlot 189 Machine.Slot.coefficients ++
    Machine.loadSlot 190 Machine.Slot.dim ++ [.const 180 1]),
  Machine.counted 190 (.seq Machine.determinant (block [.store 189 184,.add 189 189 Machine.one,.add 180 180 Machine.one]))]

theorem prepare_split : Machine.prepareLabels=Machine.seqs (firstParts++restParts) := rfl

private def gateRegs : Finset ℕ := Finset.Icc 240 245 ∪ {120,121}
private theorem gate {w : Window} {m : Memory} {len : ℕ} (base : m 0=w.ptr)
    (header : m w.ptr=(len : ℤ)) (phase : m (w.ptr+len+1+4)=0) (room : w.ptr+len+1+4 < w.hi) :
    let h := w.ptr+len+1
    let u := evalBlock Report.testOps m
    Steps w (block Report.testOps) m u 11 ∧ SameOutside gateRegs m u ∧
      Bootstrap.Restored h u ∧ u 120=0 ∧ u 121= -1 := by
  let s := w.ptr+len+1
  have above := w.above
  have lo : 257 < s := by dsimp [s]; omega
  obtain ⟨first,f,rest⟩ := DirectoryBank.restore base header (by omega)
  have read : evalBlock Machine.restore m (s+4)=0 := (f _ (by simp; omega)).trans phase
  obtain ⟨second,g,mode⟩ := DirectoryBank.load 120 rest.spill read lo room (show bits (0 : ℤ) ≤ _ from Nat.zero_le _)
  let x := evalBlock (Machine.loadSlot 120 4) (evalBlock Machine.restore m)
  have one : x 241=1 := (g 241 (by decide)).trans rest.one
  have zero : x 120=0 := mode
  let sub : Ops := [.sub 121 120 Machine.one]
  have wide : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega : 1 ≤ w.hi)
  have safe : safeBlock w sub x := by
    simp [sub,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,zero,one,wide,
      show bits 0=0 by rfl]; omega
  have fr : writesIn {121} sub x := by simp [sub,writesIn,Named.Op.lower,bank,Op.writeAddress]
  let u := evalBlock sub x
  have h := evalBlock_frame fr
  have k (i : ℕ) (hi : i ∉ ({245,120,121} : Finset ℕ)) : u i=evalBlock Machine.restore m i := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    exact (h i (by simp [hi.2.2])).trans (g i (by simp [hi.1,hi.2.1]))
  have seq := Merge.Sequence.blocks _ _ (Merge.Sequence.blocks _ _ first second) (Steps.block _ safe)
  refine ⟨seq,((f.union_trans g).union_trans h).mono (by decide),?_,(h 120 (by decide)).trans zero,?_⟩
  · exact ⟨(k 240 (by decide)).trans rest.zero,(k 241 (by decide)).trans rest.one,
      (k 242 (by decide)).trans rest.two,(k 243 (by decide)).trans rest.three,(k 244 (by decide)).trans rest.spill⟩
  · change u 121= -1
    simp [u,sub,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zero,one]

end LinftySVP.Layered.Main.Impl.Terminal.Directory
