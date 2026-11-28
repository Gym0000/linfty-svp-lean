import LinftySVP.Layered.Enumeration.Impl.Amplify.AfterRound

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Amplify

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit Main.Impl.Merge Main.Impl.Leaf

set_option linter.unusedSimpArgs false

abbrev updatePayload (p : Prices) (a : Input) := [2] ++ p.handle a

def updateWrites (c : ℕ) : Finset ℕ := Finset.range 258 ∪ {c-1,c+1}

private def trace (b len : ℕ) : List Words.Instruction :=
  let g := b+len+1
  let c := g+1+1
  [.lit 13 1,.load 21 0 b len,.add 22 0 21 b len,.add 22 22 13 (b+len) 1,
    .add 23 22 13 g 1,.store 23 0 (g+1) b,.add 7 23 13 (g+1) 1,.lit 8 0,
    .lit 25 6,.sub 16 22 25 g 6,.add 17 7 13 c 1,.lit 26 2,.store 17 26 (c+1) 2,
    .add 17 17 13 (c+1) 1,.lit 18 6,.lit 21 7]

theorem update_head {p : Prices} {a : Input} {w : Window} {m : Memory}
    (hi : w.hi ≤ (rootWindow a).hi) (base : m 0 = w.ptr) (br : m 1 = 257)
    (top : m 2 = w.hi) (head : m w.ptr = (payload p a).length)
    (room : (roundChild p a w).ptr+8 ≤ w.hi) :
    let c := roundChild p a w
    let src := w.ptr+(payload p a).length+1-6
    let u := evalBlock prepareUpdateHead m
    safeBlock (p.window a) prepareUpdateHead m ∧ SameOutside (updateWrites c.ptr) m u ∧
      HeaderArgs w c (updatePayload p a) u ∧ Copy.Cursor u src (c.ptr+2) 6 ∧
      u (c.ptr+1) = 2 ∧ u (c.ptr-1) = w.ptr := by
  let W := p.window a
  let b := w.ptr
  let n := (payload p a).length
  let g := b+n+1
  let c := roundChild p a w
  have cEq : c.ptr = g+1+1 := rfl
  have back : c.ptr-1 = g+1 := by omega
  have lo : 257 < b := w.above
  have same : c.hi = w.hi := rfl
  have lim : w.hi ≤ W.hi := hi.trans (Image.windowBounds p a).1
  have width : g+1+1+8 ≤ W.hi := by rw [← cEq]; exact room.trans lim
  have len : 6 ≤ n := by simp [n,payload,handle_length]
  have rhead : m b = n := head
  have bk (r : ℕ) (hr : r ≤ 257) : r ≠ g+1 := by dsimp [g]; omega
  have tg (r : ℕ) (hr : r ≤ 257) : r ≠ g+1+1+1 := by dsimp [g]; omega
  have gFits : 6 ≤ g := by dsimp [g]; omega
  have val : Words.valid W (updateWrites c.ptr) (trace b n) m := by
    simp only [trace,updateWrites,Words.valid,Words.Instruction.legal,Words.Instruction.dest,
      Words.Instruction.put,Words.Instruction.value,Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,
      Finsupp.update_apply,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,
      base,rhead,(by omega),ite_true,ite_false,Nat.cast_inj,cEq,back,gFits,
      bk 0 (by decide),bk 13 (by decide),bk 22 (by decide),bk 23 (by decide),
      tg 7 (by decide),tg 13 (by decide),tg 17 (by decide)]
    simp only [g,Nat.add_assoc,eq_self,or_true,true_or,true_and,and_true]
    (repeat' apply And.intro) <;> omega
  obtain ⟨safe,fr,eqn⟩ := Words.trace (by change 256 < W.hi; omega) val
  change evalBlock prepareUpdateHead m = _ at eqn
  refine ⟨safe,evalBlock_frame fr,?_⟩
  change HeaderArgs w c (updatePayload p a) (evalBlock prepareUpdateHead m) ∧
    Copy.Cursor (evalBlock prepareUpdateHead m) (g-6) (c.ptr+2) 6 ∧
    evalBlock prepareUpdateHead m (c.ptr+1) = 2 ∧
    evalBlock prepareUpdateHead m (c.ptr-1) = w.ptr
  rw [eqn]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_⟩ <;>
    simp only [trace,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
      Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Finsupp.update_apply,
      base,br,top,same,cEq,back,ite_true,ite_false,Nat.cast_inj,g,updatePayload,Prices.handle, List.nil_append,
      List.cons_append,List.length_cons,List.length_nil,Nat.reduceAdd,
      bk 0 (by decide),bk 1 (by decide),bk 2 (by decide),bk 13 (by decide),
      tg 0 (by decide),tg 1 (by decide),tg 2 (by decide),tg 7 (by decide),tg 8 (by decide),
      tg 13 (by decide),tg 16 (by decide)] <;>
    first | rfl | omega | ((repeat' split) <;> omega)

end LinftySVP.Layered.Enumeration.Impl.Amplify
