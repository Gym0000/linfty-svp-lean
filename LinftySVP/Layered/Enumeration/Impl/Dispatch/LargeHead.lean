import LinftySVP.Layered.Enumeration.Impl.Dispatch.Geometry
import LinftySVP.Layered.Enumeration.Impl.Amplify.RoundHead

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Dispatch
open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Merge Main.Impl.Leaf

set_option linter.unusedSimpArgs false

private def largeTrace (b len : ℕ) : List Words.Instruction :=
  let g := b+len+1
  let c := g+6+1
  [.lit 13 1,.load 21 0 b len,.add 22 0 21 b len,.add 22 22 13 (b+len) 1,
    .lit 25 6,.add 23 22 25 g 6,.store 23 0 (g+6) b,.add 7 23 13 (g+6) 1,.lit 8 0,
    .add 16 0 13 b 1,.add 17 7 13 c 1,.add 21 21 25 len 6,.add 18 21 8 (len+6) 0]

theorem large_head {p : Prices} {a : Input} {m : Memory}
    (pk : PacketData (rootWindow a) (seeded a) m) :
    let w := rootWindow a
    let c := seedChild a
    let xs := seeded a ++ p.handle a
    let u := evalBlock prepareLargeHead m
    safeBlock (p.window a) prepareLargeHead m ∧
      SameOutside (Amplify.callerWrites (c.ptr-1) c.ptr) m u ∧
      Amplify.HeaderArgs w c xs u ∧ Copy.Cursor u (w.ptr+1) (c.ptr+1) xs.length ∧ u (c.ptr-1) = w.ptr := by
  let W := p.window a
  let w := rootWindow a
  let b := w.ptr
  let len := (seeded a).length
  let g := b+len+1
  let c := seedChild a
  let D := Amplify.callerWrites (c.ptr-1) c.ptr
  have next : c.ptr = g+6+1 := rfl
  have back : c.ptr-1 = g+6 := by omega
  have whi : w.hi ≤ W.hi := (Image.windowBounds p a).1
  have size := (root_large_room p a).1
  change c.ptr+(seeded a ++ p.handle a).length+1+(treeDepth a.n+26)*page a.n a.S ≤ w.hi at size
  simp only [List.length_append,Amplify.handle_length] at size
  have above : 257 < b := w.above
  have head : m b = len := pk.head
  have ptr : m 0 = b := pk.base
  have outside (i : ℕ) (hi : i ≤ 257) : i ≠ g+6 := by
    dsimp [g]
    omega
  have room : b+len+1+6+1+len+6+1 ≤ W.hi := by
    rw [next] at size
    dsimp only [g] at size
    omega
  have good : Words.valid W D (largeTrace b len) m := by
    simp only [D,largeTrace,Amplify.callerWrites,Words.valid,Words.Instruction.legal,Words.Instruction.dest,
      Words.Instruction.put,Words.Instruction.value,Finsupp.update_apply,
      ptr,head,(by omega),back,next,Finset.mem_Ico,Finset.mem_union,Finset.mem_range,
      Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,ite_false,ite_true,Nat.cast_inj,
      outside 0 (by decide),outside 13 (by decide),outside 21 (by decide),
      outside 23 (by decide),outside 25 (by decide)]
    simp only [g,Finset.mem_range,Finset.mem_Ico,Finset.mem_union,Nat.add_assoc,eq_self,
      and_true,true_and,or_true,true_or]
    (repeat' apply And.intro) <;> omega
  obtain ⟨safe,fr,eqn⟩ := Words.trace (by change 256 < W.hi; omega) good
  change evalBlock prepareLargeHead m = _ at eqn
  refine ⟨safe,evalBlock_frame fr,?_⟩
  change Amplify.HeaderArgs w c (seeded a ++ p.handle a) (evalBlock prepareLargeHead m) ∧
    Copy.Cursor (evalBlock prepareLargeHead m) (w.ptr+1) (c.ptr+1) (seeded a ++ p.handle a).length ∧
    evalBlock prepareLargeHead m (c.ptr-1) = (w.ptr : ℤ)
  rw [eqn]
  have spill0 : 0 ≠ g+6 := outside 0 (by decide)
  have spill1 : 1 ≠ g+6 := outside 1 (by decide)
  have spill2 : 2 ≠ g+6 := outside 2 (by decide)
  have spill7 : 7 ≠ g+6 := outside 7 (by decide)
  have spill8 : 8 ≠ g+6 := outside 8 (by decide)
  have spill13 : 13 ≠ g+6 := outside 13 (by decide)
  have spill16 : 16 ≠ g+6 := outside 16 (by decide)
  have spill17 : 17 ≠ g+6 := outside 17 (by decide)
  have spill18 : 18 ≠ g+6 := outside 18 (by decide)
  have spill21 : 21 ≠ g+6 := outside 21 (by decide)
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩ <;>
    simp only [largeTrace,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Finsupp.update_apply,pk.base,pk.brkReg,pk.top,back,next,List.length_append,Amplify.handle_length,
      Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,ite_false,ite_true,Nat.cast_inj,
      spill0,spill1,spill2,spill7,spill8,spill13,spill16,spill17,spill18,spill21,Nat.add_zero] <;>
    first | rfl | omega | ((repeat' split) <;> omega)

end LinftySVP.Layered.Enumeration.Impl.Dispatch
