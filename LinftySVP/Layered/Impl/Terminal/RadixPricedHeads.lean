import LinftySVP.Layered.Impl.Terminal.RadixRound
import LinftySVP.Layered.Impl.Terminal.BranchFrame

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort.Priced
open Algorithm Structured Kit Termination Merge Search.Terminal

theorem count_header {w : Window} {s d n p D : ℕ} {m : Memory} (b : Bank s d n p D m)
    (top : 256 < w.hi) (src : s ≤ w.hi) (count : n ≤ w.hi) : Steps w (block countHead) m (evalBlock countHead m) 3 := by
  let tr : List Words.Instruction := [.add 152 148 240 s 0,.add 153 150 240 n 0,.lit 154 0]
  have ok : Words.valid w {152,153,154} tr m := by
    simp [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Finsupp.update_apply,b.source,b.total,b.zero]; omega
  exact Steps.block _ (Words.trace top ok).1

theorem scatter_header {w : Window} {s d n p D z : ℕ} {m : Memory} (b : Bank s d n p D m) (zeros : m 154=(z : ℤ))
    (top : 256 < w.hi) (src : s ≤ w.hi) (cap : d+2*n ≤ w.hi) (bound : z ≤ n) :
    Steps w (block scatterHead) m (evalBlock scatterHead m) 5 := by
  let tr : List Words.Instruction := [.add 152 148 240 s 0,.add 153 150 240 n 0,.add 157 149 240 d 0,
    .mul 158 154 242 z 2,.add 158 149 158 d (z*2)]
  have ok : Words.valid w {152,153,157,158} tr m := by
    simp [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Finsupp.update_apply,b.source,b.total,b.target,b.zero,b.two,zeros] <;> omega
  exact Steps.block _ (Words.trace top ok).1

theorem swap_header {w : Window} {s d n p D : ℕ} {m : Memory} (b : Bank s d n p D m)
    (top : 256 < w.hi) (src : s ≤ w.hi) (dst : d ≤ w.hi)
    (divisor : bits (D : ℤ) ≤ (w.env 0).width) (twice : bits (((D*2 : ℕ):ℤ)) ≤ (w.env 0).width)
    (stop : bits (((p+1 : ℕ):ℤ)) ≤ (w.env 0).width) : Steps w (block swapOps) m (evalBlock swapOps m) 5 := by
  let tr : List Signed.Line := [.add 152 148 240 s 0,.add 148 149 240 d 0,.add 149 152 240 s 0,.mul 151 151 242 D 2,.sub 153 160 151 (p+1 : ℕ) (D*2 : ℕ)]
  have sw : addressBits s ≤ (w.env 0).width := Rank.address_word w src
  have dw : addressBits d ≤ (w.env 0).width := Rank.address_word w dst
  have w₂ : bits (2 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 2 ≤ w.hi)
  have w₀ : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have stop' : bits ((p : ℤ)+1) ≤ (w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using stop
  have twice' : bits ((D : ℤ)*2) ≤ (w.env 0).width := by simpa only [Nat.cast_mul,Nat.cast_ofNat] using twice
  change addressBits D ≤ _ at divisor
  have ok : Signed.valid w {148,149,151,152,153} tr m := by
    simp [tr,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,
      Layered.Refines.Arithmetic.eval,Finsupp.update_apply,b.source,b.target,b.zero,b.two,b.divisor,b.stop,
      sw,dw,w₂,w₀,stop',twice',divisor] <;> omega
  exact Steps.block _ (Signed.trace top ok).1

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort.Priced
