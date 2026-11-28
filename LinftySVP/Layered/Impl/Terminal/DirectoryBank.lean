import LinftySVP.Layered.Impl.Terminal.ReportEntry
import LinftySVP.Layered.Impl.Terminal.OriginalQuery

/-! Loads and stores on the terminal spill page, including signed Bézout
and determinant words that can be wider than an address. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.DirectoryBank
open Algorithm Structured Kit

local macro "bank_eval" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) (disch := omega) [
    Machine.loadSlot, Machine.saveSlot, Machine.restore, Machine.spill, Machine.slotAddr,
    Machine.zero, Machine.one, Machine.two, Machine.three, safeBlock, safeOp, evalBlock,
    writesIn, Named.Op.lower, bank, Op.instruction, Op.writeAddress, Op.eval,
    memoryAddresses, operands, Finsupp.update_apply, Nat.cast_add, *] <;>
   (repeat' apply And.intro) <;>
   first | assumption | rfl | omega | ((repeat' split) <;> first | omega | rfl | assumption)))

theorem load {w : Window} {m : Memory} {s i : ℕ} {v : ℤ} (dst : Fin 256)
    (spill : m 244=s) (read : m (s+i)=v) (high : 257 < s) (room : s+i < w.hi)
    (width : bits v ≤ (w.env 0).width) :
    let u := evalBlock (Machine.loadSlot dst i) m
    Steps w (block (Machine.loadSlot dst i)) m u 3 ∧
      SameOutside {245,dst.val} m u ∧ u dst.val=v := by
  have off := Merge.Rank.address_word w (i := i) (by omega)
  have base := Merge.Rank.address_word w (i := s) (by omega)
  have addr : bits ((s : ℤ)+i) ≤ (w.env 0).width := by simpa using Merge.Rank.address_word w room.le
  have ea : ((s : ℤ)+i).toNat=s+i := by omega
  have hv := dst.isLt
  have safe : safeBlock w (Machine.loadSlot dst i) m := by bank_eval
  have fr : writesIn {245,dst.val} (Machine.loadSlot dst i) m := by bank_eval
  exact ⟨Steps.block _ safe,evalBlock_frame fr,by bank_eval⟩

theorem save {w : Window} {m : Memory} {s i : ℕ} {v : ℤ} (src : Fin 256)
    (distinct : src.val ≠ 245) (spill : m 244=s) (value : m src.val=v)
    (high : 257 < s) (room : s+i < w.hi) (width : bits v ≤ (w.env 0).width) :
    let u := evalBlock (Machine.saveSlot i src) m
    Steps w (block (Machine.saveSlot i src)) m u 3 ∧
      SameOutside {245,s+i} m u ∧ u (s+i)=v := by
  have off := Merge.Rank.address_word w (i := i) (by omega)
  have base := Merge.Rank.address_word w (i := s) (by omega)
  have addr : bits ((s : ℤ)+i) ≤ (w.env 0).width := by simpa using Merge.Rank.address_word w room.le
  have ea : ((s : ℤ)+i).toNat=s+i := by omega
  have safe : safeBlock w (Machine.saveSlot i src) m := by bank_eval
  have fr : writesIn {245,s+i} (Machine.saveSlot i src) m := by bank_eval
  exact ⟨Steps.block _ safe,evalBlock_frame fr,by bank_eval⟩

theorem restore {w : Window} {m : Memory} {len : ℕ} (base : m 0=w.ptr)
    (header : m w.ptr=(len : ℤ)) (room : w.ptr+len+1 ≤ w.hi) :
    let v := evalBlock Machine.restore m
    Steps w (block Machine.restore) m v 7 ∧ SameOutside (Finset.Icc 240 244) m v ∧
      Bootstrap.Restored (w.ptr+len+1) v := by
  have above := w.above
  have wptr := Merge.Rank.address_word w (i := w.ptr) (by omega)
  have wlen := Merge.Rank.address_word w (i := len) (by omega)
  have sum : bits ((w.ptr : ℤ)+len) ≤ (w.env 0).width := by
    simpa using Merge.Rank.address_word w (i := w.ptr+len) (by omega)
  have small (v : ℕ) (hv : v ≤ 3) := Merge.Rank.address_word w (i := v) (by omega)
  have w0 := small 0 (by decide)
  have w1 := small 1 (by decide)
  have w2 := small 2 (by decide)
  have w3 := small 3 (by decide)
  have safe : safeBlock w Machine.restore m := by bank_eval
  have frame : writesIn (Finset.Icc 240 244) Machine.restore m := by bank_eval
  exact ⟨Steps.block _ safe,evalBlock_frame frame,by constructor <;> bank_eval⟩

end LinftySVP.Layered.Main.Impl.Terminal.DirectoryBank
