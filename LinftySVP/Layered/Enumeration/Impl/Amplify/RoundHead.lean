import LinftySVP.Layered.Enumeration.Impl.Amplify.Pack
import LinftySVP.Layered.Enumeration.Impl.Amplify.State

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify
open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit Main.Impl.Merge Main.Impl.Leaf

set_option linter.unusedSimpArgs false

def callerWrites (b c : ℕ) : Finset ℕ := Finset.range 258 ∪ Finset.Ico b c

private def roundTrace (b len left : ℕ) : List Signed.Line :=
  let g := b+len+1
  let c := g+1+1
  [.lit 13 1,.load 21 0 b len,.add 22 0 21 b len,.add 22 22 13 (b+len : ℕ) 1,
    .store 22 4 g left,.add 23 22 13 g 1,.store 23 0 (g+1) b,.add 7 23 13 (g+1 : ℕ) 1,.lit 8 0,
    .add 16 0 13 b 1,.add 17 7 13 c 1,.add 18 21 8 len 0]

theorem round_head {W w : Window} {m : Memory} {xs : List ℤ} {left : ℕ}
    (pk : PacketData w xs m) (counter : m 4 = left) (leftFits : bits (left : ℤ) ≤ (W.env 0).width)
    (room : w.ptr+xs.length+3 < W.hi) :
    let b := w.ptr+xs.length+1
    let c := childWindow w xs.length 1
    let u := evalBlock prepareRoundHead m
    safeBlock W prepareRoundHead m ∧ SameOutside (callerWrites b c.ptr) m u ∧
      HeaderArgs w c xs u ∧ Copy.Cursor u (w.ptr+1) (c.ptr+1) xs.length ∧
      u b = left ∧ u (c.ptr-1) = w.ptr := by
  let b := w.ptr
  let len := xs.length
  let g := b+len+1
  let c := childWindow w len 1
  let D := callerWrites g c.ptr
  have cab : c.ptr = g+1+1 := rfl
  have wAbove : 257 < b := w.above
  have room' : c.ptr < W.hi := room
  have head : m b = len := pk.head
  have ptr : m 0 = b := pk.base
  have sizes : len ≤ W.hi ∧ b ≤ W.hi ∧ b+len ≤ W.hi ∧ g ≤ W.hi ∧ g+1 ≤ W.hi := by omega
  have w0 : bits (0 : ℤ) ≤ (W.env 0).width := by change 0 ≤ _; omega
  have w1 : bits (1 : ℤ) ≤ (W.env 0).width := addr_word (by omega : 1 ≤ W.hi)
  have bWidth : addressBits b ≤ (W.env 0).width := addr_word sizes.2.1
  have lenWidth : addressBits len ≤ (W.env 0).width := addr_word sizes.1
  have lenAddr : (b : ℤ)+len = (b+len : ℕ) := by omega
  have gapAddr : ((b+len : ℕ) : ℤ)+1 = g := by exact (Nat.cast_add (b+len) 1).symm
  have linkAddr : (g : ℤ)+1 = (g+1 : ℕ) := by omega
  have childAddr : ((g+1 : ℕ) : ℤ)+1 = c.ptr := by rw [cab]; omega
  have gWidth : addressBits g ≤ (W.env 0).width := addr_word sizes.2.2.2.1
  have sumWidth : addressBits (b+len) ≤ (W.env 0).width := addr_word sizes.2.2.1
  have linkWidth : addressBits (g+1) ≤ (W.env 0).width := addr_word sizes.2.2.2.2
  have cWidth : addressBits c.ptr ≤ (W.env 0).width := addr_word room'.le
  have gLow : 257 < g := by omega
  have g1Low : 257 < g+1 := by omega
  have gNe (r : ℕ) (hr : r ≤ 257) : r ≠ g := by omega
  have backNe (r : ℕ) (hr : r ≤ 257) : r ≠ g+1 := by omega
  have good : Signed.valid W D (roundTrace b len left) m := by
    simp only [D,callerWrites,roundTrace,Signed.valid,Layered.Refines.Arithmetic.eval,
      lenAddr,gapAddr,linkAddr,childAddr,w0,w1,bWidth,lenWidth,gWidth,sumWidth,linkWidth,cWidth,Signed.Line.allowed,Signed.Line.dest,
      Signed.Line.put,Signed.Line.value,Finsupp.update_apply,Int.toNat_natCast,
      Finset.mem_union,Finset.mem_range,Finset.mem_Ico,ptr,head,(by omega),counter,leftFits,
      Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,ite_false,ite_true,
      Int.add_zero,Int.natCast_eq_zero,Nat.cast_ofNat,eq_self,true_and,and_true,
      gNe 0 (by decide),gNe 13 (by decide),gNe 21 (by decide),gNe 22 (by decide),
      backNe 0 (by decide),backNe 13 (by decide),backNe 21 (by decide),backNe 23 (by decide)]
    (repeat' apply And.intro) <;> first | assumption | omega
  obtain ⟨safe,fr,eqn⟩ := Signed.trace (by change 256 < W.hi; omega) good
  change evalBlock prepareRoundHead m = _ at eqn
  refine ⟨safe,evalBlock_frame fr,?_⟩
  rw [eqn]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_⟩ <;>
    simp [roundTrace,Signed.replay,Layered.Refines.Arithmetic.eval,Signed.Line.put,Signed.Line.dest,Signed.Line.value,
      Finsupp.update_apply,pk.base,pk.brkReg,pk.top,childWindow,b,len,(by omega),g,cab,
      gNe 0 (by decide),gNe 1 (by decide),gNe 2 (by decide),gNe 13 (by decide),
      backNe 0 (by decide),backNe 1 (by decide),backNe 2 (by decide),backNe 13 (by decide)] <;> omega

end LinftySVP.Layered.Enumeration.Impl.Amplify
