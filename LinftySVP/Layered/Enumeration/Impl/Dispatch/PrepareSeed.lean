import LinftySVP.Layered.Enumeration.Impl.Dispatch.Handoff
import LinftySVP.Layered.Enumeration.Impl.Dispatch.PrepareSmall
import LinftySVP.Layered.Enumeration.Impl.Amplify.UpdateHead

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Dispatch

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Merge Main.Impl.Leaf
open Main.Impl.Calls (owned_keep)

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private theorem block_fragment (xs ys : Ops) (pc : ℕ) :
    fragment ctl (lowered (block (xs ++ ys))) pc =
      fragment ctl (lowered (block xs)) pc ++
        fragment ctl (lowered (block ys)) (pc + (lowered (block xs)).size) := by
  induction xs generalizing pc with
  | nil => change _ = [] ++ _; simp [block,Named.Stmt.lower,Stmt.size]
  | cons op ops ih =>
    change fragment ctl (.seq (lowered (.atom op)) (lowered (block (ops ++ ys)))) pc =
      fragment ctl (.seq (lowered (.atom op)) (lowered (block ops))) pc ++ _
    rw [fragment_seq,fragment_seq,ih,List.append_assoc]
    change _ = _ ++ (_ ++ fragment ctl (lowered (block ys)) (pc + ((lowered (.atom op)).size + (lowered (block ops)).size)))
    rw [Nat.add_assoc]

private theorem join_block {w : Window} {xs ys : Ops} {m v u : Memory} {i j : ℕ}
    (f : Steps w (block xs) m v i) (g : Steps w (block ys) v u j) :
    Steps w (block (xs ++ ys)) m u (i + j) := by
  apply Main.Impl.Prime.Prepare.place_equiv (f.seq g)
  intro pc
  change fragment ctl (.seq _ _) _ = _
  rw [fragment_seq,block_fragment]

private def saveHandleTrace (p : Prices) (a : Input) (b len : ℕ) : List Words.Instruction :=
  let g := b+len+1
  [.lit 13 1,.load 21 0 b len,.add 22 0 21 b len,.add 22 22 13 (b+len) 1,
    .store 22 40 g a.n,.add 23 22 13 g 1,.store 23 80 (g+1) a.S,
    .add 23 23 13 (g+1) 1,.store 23 49 (g+2) (p.coordinate.atInput a),
    .add 23 23 13 (g+2) 1,.store 23 55 (g+3) (p.logBase a),
    .add 23 23 13 (g+3) 1,.store 23 52 (g+4) (p.slots a),
    .add 23 23 13 (g+4) 1,.store 23 57 (g+5) (p.vectors a)]

private def stageSeedTrace (b len : ℕ) : List Words.Instruction :=
  let g := b+len+1
  let c := g+6+1
  [.lit 25 6,.add 23 22 25 g 6,.store 23 0 (g+6) b,.add 7 23 13 (g+6) 1,.lit 8 0,
    .add 16 0 13 b 1,.add 17 7 13 c 1,.store 17 8 (c+1) 0,.add 17 17 13 (c+1) 1,
    .add 18 21 25 len 6,.add 21 18 13 (len+6) 1]

private theorem joined_seed {m : Memory} {b : ℕ} {xs ys : List ℤ}
    (l : Copy.Stored m b xs) (r : Copy.Stored m (b+xs.length) ys) :
    Copy.Stored m b (xs++ys) := by
  intro i hi
  by_cases h : i < xs.length
  · simpa [List.getElem_append_left h] using l i h
  · have hr : i-xs.length < ys.length := by simp only [List.length_append] at hi; omega
    have e : b+xs.length+(i-xs.length) = b+i := by omega
    rw [List.getElem_append_right (by omega),← e]
    exact r _ hr

private theorem save_handle_step (p : Prices) (a : Input) {m : Memory}
    (pk : PacketData (rootWindow a) (seeded a) m) (desc : DescriptorRegs p a m) :
    let w := rootWindow a
    let g := w.ptr+(seeded a).length+1
    let u := evalBlock saveHandle m
    Steps (p.window a) (block saveHandle) m u 15 ∧
      SameOutside (Amplify.callerWrites g (g+6)) m u ∧
      u 0 = w.ptr ∧ u 1 = 257 ∧ u 2 = w.hi ∧ u 13 = 1 ∧ u 21 = (seeded a).length ∧ u 22 = g ∧
      Copy.Stored u g (p.handle a) := by
  let W := p.window a
  let w := rootWindow a
  let b := w.ptr
  let len := (seeded a).length
  let g := b+len+1
  let D := Amplify.callerWrites g (g+6)
  have whi : w.hi ≤ W.hi := (Image.windowBounds p a).1
  have size : (seedChild a).ptr + (seedPayload p a).length + 1 + 3 * page a.n a.S ≤ w.hi :=
    (root_seed_room p a).1
  have cEq : (seedChild a).ptr = g+6+1 := rfl
  have above : 257 < b := w.above
  have room : g+6 < W.hi := by rw [cEq] at size; omega
  have lb := layout_bounds p a
  have Slt := p.handle_addresses_lt a
  have nW : a.n ≤ W.hi := (show a.n ≤ a.X by change a.n ≤ a.n+a.S+1; omega).trans lb.1
  have sW : a.S ≤ W.hi := (show a.S ≤ a.X by change a.S ≤ a.n+a.S+1; omega).trans lb.1
  have hW : p.coordinate.atInput a ≤ W.hi := lb.2.2.1.trans lb.2.2.2.1
  have lW : p.logBase a ≤ W.hi := Slt.1.le
  have slW : p.slots a ≤ W.hi := Slt.2.2.2.2.le
  have vW : p.vectors a ≤ W.hi := Slt.2.2.2.1.le
  have head : m b = len := pk.head
  have ptr : m 0 = b := pk.base
  have off0 (r : ℕ) (hr : r ≤ 257) : r ≠ g := by dsimp [g]; omega
  have off (r : ℕ) (hr : r ≤ 257) (k : ℕ) : r ≠ g+k := by dsimp [g]; omega
  have good : Words.valid W D (saveHandleTrace p a b len) m := by
    simp only [D,saveHandleTrace,Amplify.callerWrites,Words.valid,Words.Instruction.legal,
      Words.Instruction.dest,Words.Instruction.put,Words.Instruction.value,Finsupp.update_apply,
      ptr,head,(by omega),desc.dimension,desc.size,desc.coord,desc.base,desc.slots,desc.vectors,
      Finset.mem_Ico,Finset.mem_union,Finset.mem_range,
      Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,ite_false,ite_true,Nat.cast_inj,
      off0 13 (by decide),off0 22 (by decide),off0 49 (by decide),off0 52 (by decide),
      off0 55 (by decide),off0 57 (by decide),off0 80 (by decide),
      off 13 (by decide) 1,off 13 (by decide) 2,off 13 (by decide) 3,off 13 (by decide) 4,
      off 23 (by decide) 1,off 23 (by decide) 2,off 23 (by decide) 3,off 23 (by decide) 4,
      off 49 (by decide) 1,
      off 52 (by decide) 1,off 52 (by decide) 2,off 52 (by decide) 3,
      off 55 (by decide) 1,off 55 (by decide) 2,
      off 57 (by decide) 1,off 57 (by decide) 2,off 57 (by decide) 3,off 57 (by decide) 4,
      nW,sW,hW,lW,slW,vW]
    simp only [g,Nat.add_assoc,eq_self,and_true,true_and,or_true,true_or]
    (repeat' apply And.intro) <;> omega
  obtain ⟨safe,fr,eqn⟩ := Words.trace (by change 256 < W.hi; omega) good
  change evalBlock saveHandle m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  change let u := evalBlock saveHandle m
    u 0 = b ∧ u 1 = 257 ∧ u 2 = w.hi ∧ u 13 = 1 ∧ u 21 = len ∧ u 22 = g ∧
    Copy.Stored u g (p.handle a)
  dsimp only
  rw [eqn]
  have o0 (k : ℕ) := off 0 (by decide) k
  have o10 := off0 1 (by decide)
  have o1 (k : ℕ) := off 1 (by decide) k
  have o20 := off0 2 (by decide)
  have o2 (k : ℕ) := off 2 (by decide) k
  have o130 := off0 13 (by decide)
  have o13 (k : ℕ) := off 13 (by decide) k
  have o210 := off0 21 (by decide)
  have o21 (k : ℕ) := off 21 (by decide) k
  have o220 := off0 22 (by decide)
  have o22 (k : ℕ) := off 22 (by decide) k
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [saveHandleTrace,Words.replay,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,pk.base,Fin.coe_ofNat_eq_mod,Nat.reduceMod,
      Nat.reduceEqDiff,ite_false,(off0 0 (by decide)),o0 1,o0 2,o0 3,o0 4,o0 5]
    rfl
  · simp only [saveHandleTrace,Words.replay,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,pk.brkReg,Fin.coe_ofNat_eq_mod,Nat.reduceMod,
      Nat.reduceEqDiff,ite_false,o10,o1 1,o1 2,o1 3,o1 4,o1 5]
    rw [ite_eq_right (by omega)]
  · simp only [saveHandleTrace,Words.replay,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,pk.top,Fin.coe_ofNat_eq_mod,Nat.reduceMod,
      Nat.reduceEqDiff,ite_false,o20,o2 1,o2 2,o2 3,o2 4,o2 5]
    repeat rw [ite_eq_right (by omega)]
  · simp only [saveHandleTrace,Words.replay,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,Fin.coe_ofNat_eq_mod,Nat.reduceMod,
      Nat.reduceEqDiff,ite_false,ite_true,o130,o13 1,o13 2,o13 3,o13 4,o13 5]
    repeat rw [ite_eq_right (by omega)]
    rfl
  · simp only [saveHandleTrace,Words.replay,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,Fin.coe_ofNat_eq_mod,Nat.reduceMod,
      Nat.reduceEqDiff,ite_false,ite_true,o210,o21 1,o21 2,o21 3,o21 4,o21 5]
    repeat rw [ite_eq_right (by omega)]
  · simp only [saveHandleTrace,Words.replay,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,Fin.coe_ofNat_eq_mod,Nat.reduceMod,
      Nat.reduceEqDiff,ite_false,ite_true,o220,o22 1,o22 2,o22 3,o22 4,o22 5]
    repeat rw [ite_eq_right (by omega)]
  · intro i hi
    have il : i < 6 := hi
    interval_cases i <;>
      (simp only [Nat.add_zero,saveHandleTrace,Words.replay,Words.Instruction.put,
        Words.Instruction.dest,Words.Instruction.value,Finsupp.update_apply,Prices.handle,
        Fin.coe_ofNat_eq_mod,Nat.reduceMod,List.getElem_cons_succ,List.getElem_cons_zero]
       dsimp only [g]
       repeat first | rw [ite_eq_left (by omega)] | rw [ite_eq_right (by omega)])

private theorem stage_seed_step (p : Prices) (a : Input) {m : Memory}
    (h0 : m 0 = (rootWindow a).ptr) (h1 : m 1 = 257) (h2 : m 2 = (rootWindow a).hi)
    (h13 : m 13 = 1) (h21 : m 21 = (seeded a).length)
    (h22 : m 22 = (rootWindow a).ptr+(seeded a).length+1) :
    let w := rootWindow a
    let c := seedChild a
    let xs := seedPayload p a
    let u := evalBlock stageSeed m
    Steps (p.window a) (block stageSeed) m u 11 ∧
      SameOutside (Amplify.updateWrites c.ptr) m u ∧
      Amplify.HeaderArgs w c xs u ∧ Copy.Cursor u (w.ptr+1) (c.ptr+2) ((seeded a).length+6) ∧
      u (c.ptr+1) = 0 ∧ u (c.ptr-1) = w.ptr := by
  let W := p.window a
  let w := rootWindow a
  let b := w.ptr
  let len := (seeded a).length
  let g := b+len+1
  let c := seedChild a
  have cEq : c.ptr = g+6+1 := rfl
  have back : c.ptr-1 = g+6 := by omega
  have whi : w.hi ≤ W.hi := (Image.windowBounds p a).1
  have size : c.ptr + (seedPayload p a).length + 1 + 3 * page a.n a.S ≤ w.hi :=
    (root_seed_room p a).1
  simp only [seedPayload,List.length_append,List.length_cons,List.length_nil,Amplify.handle_length] at size
  have above : 257 < b := w.above
  have room : g+6+1+len+7+1 ≤ W.hi := by rw [cEq] at size; omega
  have bk (r : ℕ) (hr : r ≤ 257) : r ≠ g+6 := by dsimp [g]; omega
  have tg (r : ℕ) (hr : r ≤ 257) : r ≠ g+6+1+1 := by dsimp [g]; omega
  have h0' : m 0 = b := h0
  have h21' : m 21 = len := h21
  have h22' : m 22 = g := h22
  have good : Words.valid W (Amplify.updateWrites c.ptr) (stageSeedTrace b len) m := by
    simp only [stageSeedTrace,Amplify.updateWrites,Words.valid,Words.Instruction.legal,
      Words.Instruction.dest,Words.Instruction.put,Words.Instruction.value,Finsupp.update_apply,
      h0',h13,h21',h22',cEq,back,Finset.mem_union,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton,
      Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,ite_false,ite_true,Nat.cast_inj,
      bk 0 (by decide),bk 7 (by decide),bk 13 (by decide),bk 21 (by decide),bk 23 (by decide),
      bk 25 (by decide),
      tg 8 (by decide),tg 13 (by decide),tg 17 (by decide),tg 21 (by decide),tg 25 (by decide)]
    simp only [g,Nat.add_assoc,eq_self,and_true,true_and,or_true,true_or]
    (repeat' apply And.intro) <;> omega
  obtain ⟨safe,fr,eqn⟩ := Words.trace (by change 256 < W.hi; omega) good
  change evalBlock stageSeed m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  change let u := evalBlock stageSeed m
    Amplify.HeaderArgs w c (seedPayload p a) u ∧ Copy.Cursor u (b+1) (c.ptr+2) (len+6) ∧
    u (c.ptr+1) = 0 ∧ u (c.ptr-1) = b
  dsimp only
  rw [eqn]
  have lenEq : (seedPayload p a).length = len+7 := by
    simp [seedPayload,len,Amplify.handle_length]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_⟩ <;>
    simp only [stageSeedTrace,Words.replay,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,h0,h1,h2,h13,cEq,back,lenEq,(by omega),
      Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,ite_false,ite_true,Nat.cast_inj,
      bk 0 (by decide),bk 1 (by decide),bk 2 (by decide),bk 7 (by decide),bk 8 (by decide),
      bk 13 (by decide),bk 16 (by decide),bk 17 (by decide),bk 18 (by decide),bk 21 (by decide),
      tg 0 (by decide),tg 1 (by decide),tg 2 (by decide),tg 7 (by decide),tg 8 (by decide),
      tg 13 (by decide),tg 16 (by decide),tg 17 (by decide),tg 18 (by decide),tg 21 (by decide)] <;>
    first | rfl | omega

theorem prepare_seed_packet (p : Prices) (a : Input) (F : HProp) (m : Memory)
    (h : holds ((ready a (rootWindow a) ∗ virgin p a) ∗ F) m)
    (pow : PowerResult p a m) :
    ∃ u k, Steps (p.window a) seedPacketText m u k ∧
      k ≤ 8*(seeded a).length+200 ∧ SeedStage p a F u := by
  let W := p.window a
  let w := rootWindow a
  let c := seedChild a
  let len := (seeded a).length
  let g := w.ptr+len+1
  let xs := seedPayload p a
  let body := seeded a ++ p.handle a
  have bodyLen : body.length = len+6 := by simp [body,len,Amplify.handle_length]
  have xsLen : xs.length = len+7 := by simp [xs,seedPayload,len,Amplify.handle_length]
  have split : c.ptr = g+6+1 := rfl
  have backEq : c.ptr-1 = g+6 := by omega
  have chi : c.hi = w.hi := rfl
  have high : w.hi ≤ W.hi := (Image.windowBounds p a).1
  have wLow := w.above
  have cLow := c.above
  have size := root_seed_room p a
  have fit : c.ptr+xs.length+1 ≤ c.hi := size.1.trans' (Nat.le_add_right ..)
  have fitW : c.ptr+len+8 ≤ w.hi := by rw [xsLen,chi] at fit; omega
  have pkh : holds (packet w (seeded a)) m :=
    holds_mono (fun _ (h : ready a w _) => h.2) (holds_left (holds_left h))
  let pk := packetData pkh
  obtain ⟨s1,f1,desc1⟩ := layout_values p a pow pk.top
  let t1 := evalBlock layoutValues m
  have keep1 (i : ℕ) (hi : i ≤ 2 ∨ 257 ≤ i) : t1 i = m i :=
    f1 i (by simp only [layoutScratch,Finset.mem_Ico]; omega)
  have pk1 : PacketData w (seeded a) t1 :=
    ⟨(keep1 0 (Or.inl (by decide))).trans pk.base,
      (keep1 1 (Or.inl (by decide))).trans pk.brkReg,
      (keep1 2 (Or.inl (by decide))).trans pk.top,
      (keep1 257 (Or.inr le_rfl)).trans pk.brk,
      pk.room,
      (keep1 w.ptr (Or.inr wLow.le)).trans pk.head,
      fun i hi => (keep1 _ (Or.inr (by omega))).trans (pk.word i hi)⟩
  obtain ⟨s2,f2,r0,r1,r2,r13,r21,r22,spill2⟩ := save_handle_step p a pk1 desc1
  let t2 := evalBlock saveHandle t1
  have parent2 : Copy.Stored t2 w.ptr ((len : ℤ)::seeded a) := by
    apply Amplify.stored_keep f2 (Amplify.stored_cons pk1.head pk1.word)
    intro i hi
    simp only [Amplify.callerWrites,Finset.mem_union,Finset.mem_range,Finset.mem_Ico,
      List.length_cons] at *
    dsimp only [w,g,len] at *
    omega
  obtain ⟨s3,f3,args3,cur3,tag3,link3⟩ := stage_seed_step p a r0 r1 r2 r13 r21 r22
  let t3 := evalBlock stageSeed t2
  have keep3 (i : ℕ) (lo : 257 < i) (hi : i < c.ptr-1) : t3 i = t2 i :=
    f3 i (by
      change i ∉ Amplify.updateWrites c.ptr
      simp only [Amplify.updateWrites,Finset.mem_union,Finset.mem_range,Finset.mem_insert,
        Finset.mem_singleton]; omega)
  have parent3 : Copy.Stored t3 w.ptr ((len : ℤ)::seeded a) := by
    intro i hi
    have il : i < len+1 := hi
    exact (keep3 (w.ptr+i) (by omega) (by dsimp [g,len] at split ⊢; omega)).trans (parent2 i hi)
  have spill3 : Copy.Stored t3 g (p.handle a) := by
    intro i hi
    have il : i < 6 := hi
    exact (keep3 (g+i) (by dsimp [g]; omega) (by omega)).trans (spill2 i hi)
  have bodyData : Copy.Stored t3 (w.ptr+1) body :=
    joined_seed (Amplify.stored_tail parent3)
      (by simpa only [g,len,Nat.add_assoc,Nat.add_comm 1 (seeded a).length] using spill3)
  obtain ⟨t4,cpy,f4,wroteBody⟩ := Copy.path (w := W) (xs := body)
    (by omega : 257 < w.ptr+1) (by omega : 257 < c.ptr+2)
    (by rw [bodyLen]; dsimp [g] at split; omega)
    (by rw [bodyLen]; omega)
    (Or.inr (by rw [bodyLen]; dsimp [g] at split; omega))
    (by rwa [bodyLen]) bodyData (Amplify.packet_width p a)
  have cKeep (i : ℕ) (nr : i ∉ Copy.bankWrites) (lt : i < c.ptr+2) : t4 i = t3 i :=
    f4 i (Copy.reg_outside nr lt)
  have args4 : Amplify.HeaderArgs w c xs t4 :=
    ⟨(cKeep 0 (by decide) (by omega)).trans args3.base,
      (cKeep 1 (by decide) (by omega)).trans args3.brk,
      (cKeep 2 (by decide) (by omega)).trans args3.top,
      (cKeep 7 (by decide) (by omega)).trans args3.ptr,
      (cKeep 8 (by decide) (by omega)).trans args3.zero,
      (cKeep 13 (by decide) (by omega)).trans args3.one,
      (cKeep 21 (by decide) (by omega)).trans args3.length⟩
  have childData : Copy.Stored t4 (c.ptr+1) xs := by
    change Copy.Stored t4 (c.ptr+1) (0 :: body)
    apply Amplify.stored_cons
    · exact (cKeep _ (by simp [Copy.bankWrites]; omega) (by omega)).trans tag3
    · simpa only [show c.ptr+1+1 = c.ptr+2 by omega] using wroteBody
  obtain ⟨tail,f5,baseU,ptrU,zeroU,childPk⟩ := Amplify.fill_header (w := w) (c := c) (xs := xs)
    (by dsimp [g] at split; omega) rfl high fit args4 childData
  let u := evalBlock Amplify.childHeader t4
  have frame1 : SameOutside (footprint w) m t1 :=
    f1.mono ((by decide : layoutScratch ⊆ Finset.range 258).trans (Amplify.regs_subset w))
  have frame2 : SameOutside (footprint w) t1 t2 :=
    f2.mono (Amplify.parked_writes (by change w.ptr ≤ g; dsimp [g]; omega)
      (by change g+6 ≤ w.hi; dsimp [g] at split; omega))
  have scope3 : Amplify.updateWrites c.ptr ⊆ footprint w := by
    intro i hi
    rcases Finset.mem_union.mp hi with hr | hu
    · exact Amplify.regs_subset _ hr
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> exact Amplify.packet_cell (by dsimp [g] at split; omega) (by omega)
  have frame3 : SameOutside (footprint w) t2 t3 := f3.mono scope3
  have frame4 : SameOutside (footprint w) t3 t4 :=
    f4.mono (Copy.writes_subset (by dsimp [g] at split; omega) (by rw [bodyLen]; omega))
  have frame5 : SameOutside (footprint w) t4 u :=
    f5.mono (Amplify.header_writes (xs := xs) (by dsimp [g] at split; omega) rfl fit)
  have initial := h
  rw [sep_assoc] at initial
  have owned := owned_keep (Amplify.owns_local initial)
    (frame1.trans (frame2.trans (frame3.trans (frame4.trans frame5))))
  rw [← sep_assoc] at owned
  have beforeC (i : ℕ) (lo : 257 < i) (hi : i < c.ptr) : u i = t3 i := by
    apply (f5 i (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)).trans
    exact cKeep i (by simp [Copy.bankWrites]; omega) (by omega)
  have backU : u (c.ptr-1) = w.ptr :=
    (beforeC (c.ptr-1) (by omega) (by omega)).trans link3
  have parU : Copy.Stored u w.ptr ((len : ℤ)::seeded a) := by
    intro i hi
    have il : i < len+1 := hi
    exact (beforeC (w.ptr+i) (by omega) (by dsimp [g,len] at split ⊢; omega)).trans (parent3 i hi)
  have spillU : Copy.Stored u g (p.handle a) := by
    intro i hi
    have il : i < 6 := hi
    exact (beforeC (g+i) (by dsimp [g]; omega) (by dsimp [g] at split; omega)).trans (spill3 i hi)
  have headRun : Steps W (block (layoutValues ++ saveHandle ++ stageSeed)) m t3 ((26+15)+11) :=
    join_block (join_block s1 s2) s3
  refine ⟨u,((26+15)+11)+((8*body.length+4)+4),headRun.seq (cpy.seq tail),?_,
    Amplify.stage_owned owned baseU ptrU zeroU parU spillU backU childPk size⟩
  rw [bodyLen]
  omega

end LinftySVP.Layered.Enumeration.Impl.Dispatch
