import LinftySVP.Layered.Enumeration.Impl.Radix.CompactCopy

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Radix
open Algorithm Structured
open LinftySVP.Layered.Main (Input ctl)
open Main.Impl.Kit Main.Model
open Main.Impl.Terminal.Packet (Stored)
open Main.Impl.Terminal.Directory.Sort (Pairs)
open Search.Terminal.Radix (Record)

set_option linter.unusedSimpArgs false

def selected {a : Input} (j : Journal a.n) (prev : ℤ) (x : Record) : List (Vec a.n) :=
  if prev < x.key then [vectorOf j x] else []

private theorem keyPrev_word (p : Prices) (a : Input) {prev : ℤ}
    (h : -1 ≤ prev ∧ prev < (2 : ℤ)^p.keyWidth a) : bits prev ≤ ((p.window a).env 0).width := by
  have : (0 : ℤ) < 2^p.keyWidth a := pow_pos (by decide) _
  have big : |prev| ≤ (2 : ℤ)^p.keyWidth a := abs_le.mpr ⟨by omega,by omega⟩
  rw [← Int.natCast_natAbs] at big
  exact width_pow_bound p a (by exact_mod_cast big)

private theorem next_path {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    {src count left : ℕ} {prev key : ℤ}
    (c : CompactCursor p a j m src count (left+1) prev)
    (kv : m 32 = key) (kw : bits key ≤ ((p.window a).env 0).width)
    (srcHi : src ≤ (p.window a).hi) (countHi : left+1 ≤ p.slots a) :
    let u := evalBlock compactNextOps m
    Steps (p.window a) (block compactNextOps) m u 3 ∧ SameOutside ({30,35,38} : Finset ℕ) m u ∧
    CompactCursor p a j u (src+2) count left key := by
  have hi := window_low p a
  have ws := Write.addrWidth (p.window a) srcHi
  have wl := slots_width p a countHi
  have w0 := literal_width p a (i := 0) (by decide)
  have w1 := literal_width p a (i := 1) (by decide)
  have w2 := literal_width p a (i := 2) (by decide)
  have b := c.regs; have src_ := c.src; have left_ := c.left
  have one := b.descriptor.one; have two := b.descriptor.two; have zero := b.descriptor.zero
  have dec : ((left+1 : ℕ) : ℤ)-1 = left := by omega
  have inc : (src : ℤ)+2 = (src+2 : ℕ) := (Int.natCast_add src 2).symm
  have f : SameOutside ({30,35,38} : Finset ℕ) m (evalBlock compactNextOps m) :=
    evalBlock_frame (by unfold compactNextOps; ram_eval)
  refine ⟨Steps.block _ ?_,f,⟨b.keep (fun i h => f i (by simp; omega)),?_,?_,
    (f 36 (by decide)).trans c.written,(f 37 (by decide)).trans c.dst,?_⟩⟩
  all_goals unfold compactNextOps; ram_eval

private theorem compact_arm {p : Prices} {a : Input} {j : Journal a.n} {v : Memory}
    {src count left : ℕ} {prev : ℤ} {x : Record}
    (log : LogData p a j v) (input : x ∈ records p a j) (room : count < p.slots a)
    (bank : CompactCursor p a j v src count left prev)
    (id : v 33 = x.id) (kv : v 32 = x.key) (test : v 31 = x.key-prev)
    (testWidth : bits (v 31) ≤ ((p.window a).env 0).width) (big : 256 < vectorBase p a count) :
    let vs := selected j prev x
    ∃ u k, Steps (p.window a) (.ifPos 31 emitRow .skip) v u k ∧ k ≤ 16*a.n+12 ∧
      SameOutside (scanWrites p a count (count+vs.length)) v u ∧
      CompactCursor p a j u src (count+vs.length) left prev ∧
      u 32 = x.key ∧ Stored u (vectorBase p a count) (payload vs) := by
  have ctlHi : ctl < (p.window a).hi := (by decide : 256 ≤ 264).trans_lt (window_low p a)
  by_cases take : prev < x.key
  · obtain ⟨u,run,keep,bank',data⟩ := emit_path input bank log id room
    simp only [selected,ite_eq_left take,List.length_cons,List.length_nil,Nat.zero_add,
      payload,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact ⟨u,_,Steps.ifTrue (r := 31) (by change 0 < v 31; rw [test]; omega) ctlHi testWidth run,by omega,
      keep.mono emit_scan,bank',
      (keep 32 (by simp only [emitWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico]; omega)).trans kv,data⟩
  · simp only [selected,ite_eq_right take,List.length_nil,Nat.add_zero]
    exact ⟨v.update ctl 1,3,Steps.ifFalse (r := 31) (by change ¬0 < v 31; rw [test]; omega) ctlHi testWidth (Steps.skip _ _),by omega,
      (SameOutside.refl _ _).update (scan_regs (by decide : ctl ∈ Finset.range 257)) 1,
      bank.keep (fun i hi => ctrl_keeps i (by omega)),(ctrl_keeps 32 (by decide)).trans kv,
      fun i hi => by simp [payload] at hi⟩

private theorem vector_low (p : Prices) (a : Input) : 264 < p.vectors a := by
  obtain ⟨_,b,_,w⟩ := buffers_bounds p a; have l := log_low p a; have h := log_index p a
  unfold rowsBase at h; omega

theorem compact_step {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    {src count left : ℕ} {prev : ℤ} {x : Record}
    (gl : LogData p a j m) (input : x ∈ records p a j)
    (prevBound : -1 ≤ prev ∧ prev < (2 : ℤ)^p.keyWidth a)
    (c : CompactCursor p a j m src count (left+1) prev)
    (lo : 264 < src) (top : src+2 ≤ (p.window a).hi)
    (cap : count+(left+1) ≤ p.slots a)
    (head : m src = x.key ∧ m (src+1) = x.id) :
    ∃ u k, Steps (p.window a) compactRecord m u k ∧ k ≤ 16*a.n+19 ∧
      SameOutside (scanWrites p a count (count+(selected j prev x).length)) m u ∧
      CompactCursor p a j u (src+2) (count+(selected j prev x).length) left x.key ∧
      Stored u (vectorBase p a count) (payload (selected j prev x)) := by
  have widths := record_words gl input
  obtain ⟨read,rf,test,kv,id⟩ := pair_path lo top c.src c.regs.descriptor.one c.prev
    head.1 head.2 widths.1 widths.2 (keyPrev_word p a prevBound)
  have big : 264 < vectorBase p a count := (vector_low p a).trans_le (by unfold vectorBase; omega)
  have testWidth : bits ((evalBlock readPairOps m) 31) ≤ ((p.window a).env 0).width :=
    test.symm ▸ keyDiff_width p a (record_key_bounds gl input) prevBound
  obtain ⟨u,k,run,paid,keep,out,readKey,data⟩ :=
    compact_arm (gl.keep (fun i h _ => rf i (by simp only [Finset.mem_insert,Finset.mem_singleton]; have := log_low p a; omega)))
      input (by omega) (c.keepRegs (fun i hi => rf i (by simp; omega))) id kv test testWidth (by omega)
  obtain ⟨last,lf,fin⟩ := next_path out readKey widths.1 ((Nat.le_add_right src 2).trans top)
    ((Nat.le_add_left _ count).trans cap)
  exact ⟨_,_,read.seq (run.seq last),by omega,
    (rf.mono ((by decide : ({31,32,33} : Finset ℕ) ⊆ Finset.range 257).trans scan_regs)).trans
      (keep.trans (lf.mono ((by decide : ({30,35,38} : Finset ℕ) ⊆ Finset.range 257).trans scan_regs))),
    fin, fun i hi => (lf _ (by simp only [Finset.mem_insert,Finset.mem_singleton]; omega)).trans (data i hi)⟩

private theorem join_stored {m : Memory} {base : ℕ} {xs ys : List ℤ}
    (hx : Stored m base xs) (hy : Stored m (base+xs.length) ys) : Stored m base (xs++ys) := fun i hi => by
  by_cases left : i < xs.length
  · rw [List.getElem_append_left left]; exact hx i left
  · rw [List.getElem_append_right (by omega)]
    simpa only [show base+xs.length+(i-xs.length) = base+i by omega] using
      hy (i-xs.length) (by simp only [List.length_append] at hi; omega)

theorem compact_loop {p : Prices} {a : Input} {j : Journal a.n}
    (xs : List Record) {m : Memory} {src count : ℕ} {prev : ℤ}
    (gl : LogData p a j m) (all : ∀ x ∈ xs, x ∈ records p a j)
    (prevBound : -1 ≤ prev ∧ prev < (2 : ℤ)^p.keyWidth a)
    (lo : 264 < src) (srcHi : src+2*xs.length ≤ p.vectors a)
    (cap : count+xs.length ≤ p.slots a)
    (input : Pairs m src xs) (cur : CompactCursor p a j m src count xs.length prev) :
    let vs := (dedupAfter prev xs).map (vectorOf j)
    ∃ u k, Steps (p.window a) (.whilePos 38 compactRecord) m u k ∧ k ≤ (16*a.n+22)*xs.length+3 ∧
      SameOutside (scanWrites p a count (count+vs.length)) m u ∧
      (∃ last, CompactCursor p a j u (src+2*xs.length) (count+vs.length) 0 last) ∧
      Stored u (vectorBase p a count) (payload vs) := by
  have ctlHi : ctl < (p.window a).hi := (by decide : 256 ≤ 264).trans_lt (window_low p a)
  have ctrl : ∀ i stop, ctl ∈ scanWrites p a i stop := fun _ _ => scan_regs (by decide : ctl ∈ Finset.range 257)
  have hv := (p.handle_addresses_lt a).2.2.2.1; have lb := log_low p a
  have ib := log_index p a; have geom := buffers_bounds p a
  induction xs generalizing src count prev m with
  | nil =>
    simp only [dedupAfter,List.map_nil,List.length_nil,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
    have guard : m 38 = 0 := cur.left
    exact ⟨_,3,Steps.whileDone (r := 38) (by change ¬0 < m 38; rw [guard]; decide) ctlHi (guard.symm ▸ literal_width p a (i := 0) (by decide)),
      le_rfl,(SameOutside.refl _ _).update (ctrl _ _) _,⟨prev,cur.keep (fun i hi => ctrl_keeps i (by omega))⟩,
      fun i hi => by simp [payload] at hi⟩
  | cons x xs ih =>
    simp only [List.length_cons] at cap srcHi
    obtain ⟨u,k,step,bill,keep,cu,data⟩ :=
      compact_step gl (all _ (by simp)) prevBound cur lo (by omega) cap ⟨input.1,input.2.1⟩
    let t := u.update ctl 1; let emit := selected j prev x; let i := count+emit.length
    have keep' : SameOutside (scanWrites p a count i) m t := keep.update (ctrl _ _) 1
    have selectedLen : emit.length ≤ 1 := by dsimp [emit,selected]; split <;> simp
    have keepBelow (x : ℕ) (l : 256 < x) (h : x ≤ p.vectors a) : t x = m x :=
      keep' x (not_scan_below l (by unfold vectorBase; omega))
    have sub := record_key_bounds gl (all x (by simp))
    obtain ⟨v,k',run,paid,frame,done,out⟩ := ih (m := t) (src := src+2) (count := i) (prev := x.key)
      (gl.keep (fun i lo hi => keepBelow _ (by omega) (by have := geom.2.1; have := geom.2.2.2; omega)))
      (fun y hy => all y (by simp [hy])) ⟨by omega,sub.2⟩ (by omega) (by omega) (by dsimp [i]; omega)
      (input.2.2.keep (fun i lo hi => keepBelow _ (by omega) (by omega))) (cu.keep (fun i hi => ctrl_keeps i (by omega)))
    let ys := (dedupAfter x.key xs).map (vectorOf j)
    have join : (dedupAfter prev (x::xs)).map (vectorOf j) = emit++ys := by
      dsimp [emit,ys,selected,dedupAfter]; split <;> simp [*]
    simp only [join, show count+(emit++ys).length = i+ys.length by simp [i,Nat.add_assoc]]
    have part : Stored v (vectorBase p a count) (payload emit) := fun k hk => by
      have below : vectorBase p a count+k < vectorBase p a i := by
        simp only [vectorBase,i,payload_length,Nat.add_mul] at hk ⊢; omega
      exact (frame _ (not_scan_below (by unfold vectorBase; omega) below)).trans
        (by simpa only [t,Finsupp.update_apply,ite_eq_right (show vectorBase p a count+k ≠ ctl by change _ ≠ 256; unfold vectorBase; omega)] using data k hk)
    have addr : vectorBase p a i = vectorBase p a count+(payload emit).length := by
      simp [vectorBase,i,Nat.add_mul,Nat.add_assoc]
    refine ⟨v,_,Steps.whileMore (r := 38) (by change 0 < m 38; rw [cur.left]; simp) ctlHi
      (cur.left.symm ▸ slots_width p a (by simp only [List.length_cons]; omega)) step run,
      by simp only [List.length_cons,Nat.mul_succ]; omega,
      (keep'.mono (scan_mono le_rfl (Nat.le_add_right ..))).trans (frame.mono (scan_mono (Nat.le_add_right ..) le_rfl)),
      (show src+2*(x::xs).length = src+2+2*xs.length by simp only [List.length_cons,Nat.mul_succ]; omega) ▸ done,
      by simpa only [payload,List.flatMap_append] using join_stored part (addr ▸ out)⟩

end LinftySVP.Layered.Enumeration.Impl.Radix
