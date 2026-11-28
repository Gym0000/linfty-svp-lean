import LinftySVP.Layered.Enumeration.Impl.Dispatch.PrepareLarge
import LinftySVP.Layered.Enumeration.Impl.Dispatch.CallGlue

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Dispatch

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Merge Main.Impl.Leaf
open Main.Impl.Calls (owned_keep)

set_option linter.unusedSimpArgs false

private def smallHeadTrace (b len : ℕ) : List Words.Instruction :=
  let g := b+len+1
  let c := g+6+1
  [.lit 13 1,.load 21 0 b len,.add 22 0 21 b len,.add 22 22 13 (b+len) 1,
    .lit 25 6,.add 23 22 25 g 6,.store 23 0 (g+6) b,.add 7 23 13 (g+6) 1,.lit 8 0,
    .add 16 0 13 b 1,.add 17 7 13 c 1,.lit 18 3]

private def smallHandleTrace (g c : ℕ) : List Words.Instruction :=
  [.add 16 22 8 g 0,.lit 26 4,.add 17 7 26 c 4,.lit 18 6,.lit 21 9]

private theorem wordsB_len_one {a : Input} (hn : a.n = 1) : (wordsB a.B).length = 3 := by
  simp [wordsB,wordsV,wordsQ,List.length_flatten,List.map_ofFn,Function.comp_def,hn]

private theorem joined_small {m : Memory} {b : ℕ} {xs ys : List ℤ}
    (l : Copy.Stored m b xs) (r : Copy.Stored m (b+xs.length) ys) :
    Copy.Stored m b (xs++ys) := by
  intro i hi
  by_cases h : i < xs.length
  · simpa [List.getElem_append_left h] using l i h
  · have hr : i-xs.length < ys.length := by simp only [List.length_append] at hi; omega
    have e : b+xs.length+(i-xs.length) = b+i := by omega
    rw [List.getElem_append_right (by omega),← e]
    exact r _ hr

private theorem small_head {p : Prices} {a : Input} {m : Memory} (hn : a.n = 1)
    (pk : PacketData (rootWindow a) (seeded a) m) :
    let w := rootWindow a
    let c := seedChild a
    let g := w.ptr+(seeded a).length+1
    let u := evalBlock prepareSmallHead m
    safeBlock (p.window a) prepareSmallHead m ∧
      SameOutside (Amplify.callerWrites (c.ptr-1) c.ptr) m u ∧
      u 0 = w.ptr ∧ u 1 = 257 ∧ u 2 = w.hi ∧ u 7 = c.ptr ∧ u 8 = 0 ∧ u 13 = 1 ∧ u 22 = g ∧
      Copy.Cursor u (w.ptr+1) (c.ptr+1) 3 ∧ u (c.ptr-1) = w.ptr := by
  let W := p.window a
  let w := rootWindow a
  let b := w.ptr
  let len := (seeded a).length
  let g := b+len+1
  let c := seedChild a
  let D := Amplify.callerWrites (c.ptr-1) c.ptr
  have next : c.ptr = g+6+1 := rfl
  have whi : w.hi ≤ W.hi := (Image.windowBounds p a).1
  have size := (root_small_room p a).1
  change c.ptr+(wordsB a.B ++ p.handle a).length+1+3*page a.n a.S ≤ w.hi at size
  simp only [List.length_append,wordsB_len_one hn,Amplify.handle_length] at size
  have above : 257 < b := w.above
  have head : m b = len := pk.head
  have ptr : m 0 = b := pk.base
  have outside (i : ℕ) (hi : i ≤ 257) : i ≠ g+6 := by dsimp [g]; omega
  have room : b+len+1+6+1+10 ≤ W.hi := by
    rw [next] at size
    dsimp only [g] at size
    omega
  have good : Words.valid W D (smallHeadTrace b len) m := by
    simp only [D,smallHeadTrace,Amplify.callerWrites,Words.valid,Words.Instruction.legal,
      Words.Instruction.dest,Words.Instruction.put,Words.Instruction.value,Finsupp.update_apply,
      ptr,head,(by omega),(by omega),next,Finset.mem_Ico,Finset.mem_union,Finset.mem_range,
      Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,ite_false,ite_true,Nat.cast_inj,
      outside 0 (by decide),outside 13 (by decide),outside 21 (by decide),
      outside 23 (by decide),outside 25 (by decide)]
    simp only [g,Finset.mem_range,Finset.mem_Ico,Finset.mem_union,Nat.add_assoc,eq_self,
      and_true,true_and,or_true,true_or]
    (repeat' apply And.intro) <;> (dsimp only [w,c,g] at *; omega)
  obtain ⟨safe,fr,eqn⟩ := Words.trace (by change 256 < W.hi; omega) good
  change evalBlock prepareSmallHead m = _ at eqn
  refine ⟨safe,evalBlock_frame fr,?_⟩
  change let u := evalBlock prepareSmallHead m
    u 0 = b ∧ u 1 = 257 ∧ u 2 = w.hi ∧ u 7 = c.ptr ∧ u 8 = 0 ∧ u 13 = 1 ∧ u 22 = g ∧
    Copy.Cursor u (b+1) (c.ptr+1) 3 ∧ u (c.ptr-1) = b
  dsimp only
  rw [eqn]
  have o1 := outside 1 (by decide)
  have o2 := outside 2 (by decide)
  have o7 := outside 7 (by decide)
  have o8 := outside 8 (by decide)
  have o13 := outside 13 (by decide)
  have o16 := outside 16 (by decide)
  have o17 := outside 17 (by decide)
  have o18 := outside 18 (by decide)
  have o22 := outside 22 (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_⟩,?_⟩ <;>
    simp only [smallHeadTrace,Words.replay,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,pk.base,pk.brkReg,pk.top,(by omega),next,
      Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,ite_false,ite_true,Nat.cast_inj,
      (outside 0 (by decide)),o1,o2,o7,o8,o13,o16,o17,o18,o22] <;>
    first | rfl | omega

private def handleWrites : Finset ℕ := {16,17,18,21,26}

private theorem small_handle {p : Prices} {a : Input} {m : Memory} (hn : a.n = 1)
    (h0 : m 0 = (rootWindow a).ptr) (h1 : m 1 = 257) (h2 : m 2 = (rootWindow a).hi)
    (h7 : m 7 = (seedChild a).ptr) (h8 : m 8 = 0) (h13 : m 13 = 1)
    (h22 : m 22 = (rootWindow a).ptr+(seeded a).length+1) :
    let w := rootWindow a
    let c := seedChild a
    let g := w.ptr+(seeded a).length+1
    let u := evalBlock prepareSmallHandle m
    safeBlock (p.window a) prepareSmallHandle m ∧ SameOutside handleWrites m u ∧
      Amplify.HeaderArgs w c (smallPayload p a) u ∧ Copy.Cursor u g (c.ptr+4) 6 := by
  let W := p.window a
  let w := rootWindow a
  let g := w.ptr+(seeded a).length+1
  let c := seedChild a
  have whi : w.hi ≤ W.hi := (Image.windowBounds p a).1
  have size := (root_small_room p a).1
  change c.ptr+(wordsB a.B ++ p.handle a).length+1+3*page a.n a.S ≤ w.hi at size
  simp only [List.length_append,wordsB_len_one hn,Amplify.handle_length] at size
  have cEq : c.ptr = g+6+1 := rfl
  have above : 257 < w.ptr := w.above
  have good : Words.valid W handleWrites (smallHandleTrace g c.ptr) m := by
    dsimp only [w,c,g] at *
    simp only [smallHandleTrace,handleWrites,Words.valid,Words.Instruction.legal,
      Words.Instruction.dest,Words.Instruction.put,Words.Instruction.value,Finsupp.update_apply,
      h7,h8,h22,Finset.mem_insert,Finset.mem_singleton,Fin.coe_ofNat_eq_mod,Nat.reduceMod,
      Nat.reduceEqDiff,ite_false,ite_true,Nat.cast_inj,eq_self,true_or,or_true,and_true,true_and]
    (repeat' apply And.intro) <;> omega
  obtain ⟨safe,fr,eqn⟩ := Words.trace (by change 256 < W.hi; omega) good
  change evalBlock prepareSmallHandle m = _ at eqn
  refine ⟨safe,evalBlock_frame fr,?_⟩
  change Amplify.HeaderArgs w c (smallPayload p a) (evalBlock prepareSmallHandle m) ∧
    Copy.Cursor (evalBlock prepareSmallHandle m) g (c.ptr+4) 6
  rw [eqn]
  have lenEq : (smallPayload p a).length = 9 := by
    simp [smallPayload,wordsB_len_one hn,Amplify.handle_length]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;>
    simp only [smallHandleTrace,Words.replay,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,h0,h1,h2,h7,h8,h13,lenEq,
      Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,ite_false,ite_true,Nat.cast_inj,
      Nat.add_zero] <;> rfl

theorem prepare_small (p : Prices) (a : Input) (hn : a.n < 2) (F : HProp) (m : Memory)
    (h : SeededState p a (rootWindow a) F m) :
    ∃ u k, Steps (p.window a) prepareSmall m u k ∧ k ≤ solverGlue a - 65 ∧ SmallStage p a F u := by
  have hn1 : a.n = 1 := by have := a.valid.1; omega
  let W := p.window a
  let w := rootWindow a
  let c := seedChild a
  let g := w.ptr+(seeded a).length+1
  let xs := smallPayload p a
  have wbLen : (wordsB a.B).length = 3 := wordsB_len_one hn1
  have xsLen : xs.length = 9 := by simp [xs,smallPayload,wbLen,Amplify.handle_length]
  have seedGe : 3 ≤ (seeded a).length := by
    have l := Main.Impl.Amplify.len_ge a
    change 1+2*(a.n*a.n)+2*a.n ≤ (seeded a).length at l
    omega
  have split : c.ptr = g+6+1 := rfl
  have backEq : c.ptr-1 = g+6 := by omega
  have high : w.hi ≤ W.hi := (Image.windowBounds p a).1
  have wLow := w.above
  have cLow := c.above
  have size := root_small_room p a
  have fit : c.ptr+xs.length+1 ≤ c.hi := size.1.trans' (Nat.le_add_right ..)
  have fitW : c.ptr+10 ≤ w.hi := by rw [xsLen] at fit; exact fit
  have pkh : holds (packet w (seeded a)) m :=
    holds_mono (fun _ (h : ready a w _) => h.2) (holds_left (holds_left h.1))
  let pk := packetData pkh
  obtain ⟨safe1,f1,r0,r1,r2,r7,r8,r13,r22,cur1,link1⟩ := small_head (p := p) hn1 pk
  let t1 := evalBlock prepareSmallHead m
  have keep1 (i : ℕ) (hi : 257 < i) (hb : i < c.ptr-1) : t1 i = m i :=
    f1 i (by
      change i ∉ Amplify.callerWrites (c.ptr-1) c.ptr
      simp only [Amplify.callerWrites,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]; omega)
  have parent1 : Copy.Stored t1 w.ptr (((seeded a).length : ℤ)::seeded a) := by
    apply Amplify.stored_keep f1 (Amplify.stored_cons pk.head pk.word)
    intro i hi
    simp only [Amplify.callerWrites,Finset.mem_union,Finset.mem_range,Finset.mem_Ico,
      List.length_cons] at *
    have cp : (seedChild a).ptr = w.ptr+(seeded a).length+1+6+1 := rfl
    omega
  have spill1 : Copy.Stored t1 g (p.handle a) := by
    intro i hi
    have bound : i < 6 := by simpa only [Amplify.handle_length] using hi
    exact (keep1 _ (by dsimp [g]; omega) (by omega)).trans (h.2 i hi)
  have basisData : Copy.Stored t1 (w.ptr+1) (wordsB a.B) := by
    have full : Main.Impl.Terminal.Packet.Stored t1 (w.ptr+1) (seeded a) := Amplify.stored_tail parent1
    rw [Main.Impl.Amplify.len_split a] at full
    exact Main.Impl.Terminal.Packet.left (xs := wordsB a.B) full
  have basisWidth : ∀ z ∈ wordsB a.B, bits z ≤ (W.env 0).width := by
    intro z hz
    apply Amplify.packet_width p a z
    apply List.mem_append_left
    rw [Main.Impl.Amplify.len_split a]
    exact List.mem_append_left _ hz
  obtain ⟨t2,cpy1,f2,wroteB⟩ := Copy.path (w := W) (xs := wordsB a.B)
    (by omega : 257 < w.ptr+1) (by omega : 257 < c.ptr+1)
    (by rw [wbLen]; omega) (by rw [wbLen]; omega) (Or.inr (by rw [wbLen]; dsimp [g] at split; omega))
    (by rwa [wbLen]) basisData basisWidth
  have c1Keep (i : ℕ) (nr : i ∉ Copy.bankWrites) (lt : i < c.ptr+1) : t2 i = t1 i :=
    f2 i (Copy.reg_outside nr lt)
  obtain ⟨safe3,f3,args3,cur3⟩ := small_handle (p := p) hn1
    ((c1Keep 0 (by decide) (by omega)).trans r0)
    ((c1Keep 1 (by decide) (by omega)).trans r1)
    ((c1Keep 2 (by decide) (by omega)).trans r2)
    ((c1Keep 7 (by decide) (by omega)).trans r7)
    ((c1Keep 8 (by decide) (by omega)).trans r8)
    ((c1Keep 13 (by decide) (by omega)).trans r13)
    ((c1Keep 22 (by decide) (by omega)).trans r22)
  let t3 := evalBlock prepareSmallHandle t2
  have keep3 (i : ℕ) (hi : 257 < i) : t3 i = t2 i :=
    f3 i (by simp only [handleWrites,Finset.mem_insert,Finset.mem_singleton]; omega)
  have spill3 : Copy.Stored t3 g (p.handle a) := by
    intro i hi
    have il : i < 6 := hi
    exact (keep3 _ (by dsimp [g]; omega)).trans
      ((c1Keep _ (by simp [Copy.bankWrites]; dsimp [g]; omega) (by dsimp [g] at split; omega)).trans (spill1 i hi))
  have cur3' : Copy.Cursor t3 g (c.ptr+4) (p.handle a).length := by
    rwa [Amplify.handle_length]
  obtain ⟨t4,cpy2,f4,wroteH⟩ := Copy.path (w := W) (xs := p.handle a)
    (by dsimp [g]; omega : 257 < g) (by omega : 257 < c.ptr+4)
    (by rw [Amplify.handle_length]; dsimp [g] at split; omega)
    (by rw [Amplify.handle_length]; omega)
    (Or.inr (by rw [Amplify.handle_length]; dsimp [g] at split; omega))
    cur3' spill3 (fun _ hz => p.handle_bits_zero a hz)
  have c2Keep (i : ℕ) (nr : i ∉ Copy.bankWrites) (lt : i < c.ptr+4) : t4 i = t3 i :=
    f4 i (Copy.reg_outside nr lt)
  have args4 : Amplify.HeaderArgs w c xs t4 :=
    ⟨(c2Keep 0 (by decide) (by omega)).trans args3.base,
      (c2Keep 1 (by decide) (by omega)).trans args3.brk,
      (c2Keep 2 (by decide) (by omega)).trans args3.top,
      (c2Keep 7 (by decide) (by omega)).trans args3.ptr,
      (c2Keep 8 (by decide) (by omega)).trans args3.zero,
      (c2Keep 13 (by decide) (by omega)).trans args3.one,
      (c2Keep 21 (by decide) (by omega)).trans args3.length⟩
  have wroteB4 : Copy.Stored t4 (c.ptr+1) (wordsB a.B) := by
    intro i hi
    have il : i < 3 := by rwa [wbLen] at hi
    exact (c2Keep _ (by simp [Copy.bankWrites]; omega) (by omega)).trans
      ((keep3 _ (by omega)).trans (wroteB i hi))
  have childData : Copy.Stored t4 (c.ptr+1) xs :=
    joined_small wroteB4 (by simpa only [wbLen,show c.ptr+1+3 = c.ptr+4 by omega] using wroteH)
  obtain ⟨tail,f5,baseU,ptrU,zeroU,childPk⟩ := Amplify.fill_header (w := w) (c := c) (xs := xs)
    (by dsimp [g] at split; omega) rfl high fit args4 childData
  let u := evalBlock Amplify.childHeader t4
  have frame1 : SameOutside (footprint w) m t1 :=
    f1.mono (Amplify.parked_writes (by change w.ptr ≤ c.ptr-1; dsimp [g] at split; omega)
      (by change c.ptr ≤ w.hi; omega))
  have frame2 : SameOutside (footprint w) t1 t2 :=
    f2.mono (Copy.writes_subset (by dsimp [g] at split; omega) (by rw [wbLen]; omega))
  have frame3 : SameOutside (footprint w) t2 t3 :=
    f3.mono ((by decide : handleWrites ⊆ Finset.range 258).trans (Amplify.regs_subset w))
  have frame4 : SameOutside (footprint w) t3 t4 :=
    f4.mono (Copy.writes_subset (by dsimp [g] at split; omega) (by rw [Amplify.handle_length]; omega))
  have frame5 : SameOutside (footprint w) t4 u :=
    f5.mono (Amplify.header_writes (xs := xs) (by dsimp [g] at split; omega) rfl fit)
  have initial := h.1
  rw [sep_assoc] at initial
  have owned := owned_keep (Amplify.owns_local initial)
    (frame1.trans (frame2.trans (frame3.trans (frame4.trans frame5))))
  rw [← sep_assoc] at owned
  have beforeC (i : ℕ) (lo : 257 < i) (hi : i < c.ptr) : u i = t1 i := by
    apply (f5 i (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)).trans
    apply (c2Keep i (by simp [Copy.bankWrites]; omega) (by omega)).trans
    apply (keep3 i lo).trans
    exact c1Keep i (by simp [Copy.bankWrites]; omega) (by omega)
  have backU : u (c.ptr-1) = w.ptr :=
    (beforeC (c.ptr-1) (by dsimp only [c,g] at split ⊢; omega) (by dsimp only [c,g] at split ⊢; omega)).trans link1
  have parU : Copy.Stored u w.ptr (((seeded a).length : ℤ)::seeded a) := by
    intro i hi
    have il : i < (seeded a).length+1 := hi
    exact (beforeC (w.ptr+i) (by omega) (by dsimp [g] at split; omega)).trans (parent1 i hi)
  have spillU : Copy.Stored u g (p.handle a) := by
    intro i hi
    have il : i < 6 := hi
    exact (beforeC (g+i) (by dsimp [g]; omega) (by dsimp [g] at split; omega)).trans (spill1 i hi)
  have cpy1' : Steps W Copy.code t1 t2 28 := by simpa only [wbLen] using cpy1
  have cpy2' : Steps W Copy.code t3 t4 52 := by simpa only [Amplify.handle_length] using cpy2
  refine ⟨u,12+(28+(5+(52+4))),
    (Steps.block _ safe1).seq (cpy1'.seq ((Steps.block _ safe3).seq (cpy2'.seq tail))),?_,
    Amplify.stage_owned owned baseU ptrU zeroU parU spillU backU childPk size⟩
  unfold solverGlue
  omega

end LinftySVP.Layered.Enumeration.Impl.Dispatch
