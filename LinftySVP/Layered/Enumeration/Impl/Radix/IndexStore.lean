import LinftySVP.Layered.Enumeration.Impl.Radix.IndexCursor

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Radix
open Algorithm Structured
open LinftySVP.Layered.Main (Input Window ctl)
open Main.Impl.Kit
open Main.Impl.Terminal.Directory.Sort (Pairs)
open Main.Impl.Terminal.Packet (Stored)
open Search.Terminal.Radix (Record)

set_option linter.unusedSimpArgs false

private theorem index_store {w : Window} {m : Memory} {dst src stride i left : ℕ} {key : ℤ}
    (lo : 264 < dst) (hi : dst+2 ≤ w.hi)
    (target : m 36 = dst) (read : m 34 = src) (st : m 24 = stride)
    (id : m 37 = i) (cnt : m 38 = ((left+1 : ℕ) : ℤ)) (k : m 32 = key) (one : m 6 = 1) (two : m 4 = 2)
    (ws : bits (src : ℤ) ≤ (w.env 0).width) (wst : bits (stride : ℤ) ≤ (w.env 0).width)
    (wi : bits (i : ℤ) ≤ (w.env 0).width) (wc : bits ((left+1 : ℕ) : ℤ) ≤ (w.env 0).width)
    (wk : bits key ≤ (w.env 0).width) :
    let u := evalBlock indexRecordEnd m
    Steps w (block indexRecordEnd) m u 7 ∧
    SameOutside (({34,36,37,38,45} : Finset ℕ) ∪ {dst,dst+1}) m u ∧
    u dst = key ∧ u (dst+1) = i ∧
    u 34 = ((src+stride : ℕ) : ℤ) ∧ u 36 = ((dst+2 : ℕ) : ℤ) ∧
    u 37 = ((i+1 : ℕ) : ℤ) ∧ u 38 = left := by
  have d1 : (dst : ℤ)+1 = (dst+1 : ℕ) := (Int.natCast_add dst 1).symm
  have addr1 : ((dst : ℤ)+1).toNat = dst+1 := (congrArg Int.toNat d1).trans (Int.toNat_natCast _)
  have wh : bits ((dst : ℤ)+1) ≤ (w.env 0).width := by rw [d1]; exact Write.addrWidth _ (by omega)
  have wd : bits (dst : ℤ) ≤ (w.env 0).width := Write.addrWidth _ (by omega)
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := Write.addrWidth _ (show 1 ≤ w.hi by omega)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := Write.addrWidth _ (show 2 ≤ w.hi by omega)
  have ne1 (r : ℕ) (h : r ≤ 264) : r ≠ dst := by omega
  have ne2 (r : ℕ) (h : r ≤ 264) : r ≠ dst+1 := by omega
  have ne1' (r : ℕ) (h : r ≤ 264) : dst ≠ r := by omega
  have ne2' (r : ℕ) (h : r ≤ 264) : dst+1 ≠ r := by omega
  have dec : ((left+1 : ℕ) : ℤ)-1 = left := by omega
  have er : (src : ℤ)+(stride : ℤ) = (src+stride : ℕ) := (Int.natCast_add ..).symm
  have ed : (dst : ℤ)+2 = (dst+2 : ℕ) := (Int.natCast_add dst 2).symm
  have ei : (i : ℤ)+1 = (i+1 : ℕ) := (Int.natCast_add i 1).symm
  have ne : dst ≠ dst+1 := by omega
  have seen : (dst+1) ≠ dst := ne.symm
  have frame : writesIn (({34,36,37,38,45} : Finset ℕ) ∪ {dst,dst+1}) indexRecordEnd m := by
    ram_step [indexRecordEnd,addr1,ne1,Nat.reduceLeDiff,target,one]
  refine ⟨Steps.block indexRecordEnd ?_,evalBlock_frame frame,?_⟩
  · ram_step [indexRecordEnd,addr1,ne1,ne2,Nat.reduceLeDiff,target,read,st,id,cnt,k,one,two,ws,wst,wi,wc,wk,wh,wd,w1,w2]
  · ram_step [indexRecordEnd,addr1,ne1,ne2,ne1',ne2',Nat.reduceLeDiff,target,read,st,id,cnt,k,one,two,ne,seen,dec,er,ed,ei]

theorem index_step {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    (lg : LogData p a j m) (i : Fin (liveCount j)) (c : IndexCursor p a j i.val m) :
    ∃ u k, Steps (p.window a) indexRecord m u k ∧ k ≤ 9*a.n+14 ∧
      SameOutside (indexWrites p a i.val (i.val+1)) m u ∧ IndexCursor p a j (i.val+1) u ∧
      Pairs u (bufferA p a+2*i.val) [indexRecordAt p a j i] := by
  let n := a.n; let idx := i.val; let src := keyBase p a (j.first+idx)
  let dst := bufferA p a+2*idx; let xs := List.ofFn (coord a.B (liveVector j i))
  let left := liveCount j-(idx+1)
  have active : idx < liveCount j := i.isLt
  have hix : j.first+idx < j.rows.length := by unfold liveCount at active; omega
  have bound := row_before_index (p := p) (a := a) (hix.trans_le lg.room)
  have hi := (p.handle_addresses_lt a).2.1
  have len : xs.length = n := List.length_ofFn
  have srcHi : src+xs.length ≤ (p.window a).hi := len.symm ▸ bound.trans hi.le
  have srcLow : 264 < src := by have := log_low p a; unfold src keyBase rowBase rowsBase; omega
  have reg := window_low p a; have hbuf := buffers_bounds p a
  have lowA := log_low p a; have a0 := log_index p a
  have dstLo : 264 < dst := by unfold dst rowsBase at *; omega
  have a2 := Nat.mul_le_mul_left 2 (active.trans_le lg.live_bounds.2)
  have dstHi : dst+2 ≤ (p.window a).hi := by have hv := (p.handle_addresses_lt a).2.2.2.1; dsimp [dst,idx] at *; omega
  have kept {x y : Memory} (f : SameOutside keyRegisters x y) {i : ℕ} (c : IndexCursor p a j i x) :
      IndexCursor p a j i y := c.keep (fun r hr => f r (by simp [keyRegisters]; omega))
  obtain ⟨head,frame,start⟩ := key_start c ((Nat.le_add_right src xs.length).trans srcHi)
  let v := evalBlock indexRecordStart m
  have data : Stored v src xs := fun k hk =>
    (frame _ (by simp [keyRegisters]; omega)).trans (lg.coords (j.first+idx) hix k hk)
  have dataWidth : ∀ z ∈ xs, bits z ≤ p.coordinate.atInput a := fun z zmem => by
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp zmem; exact (lg.good _ (liveVector_mem j i)).2.2.2 t
  obtain ⟨u,k,inner,paid,stay,packed⟩ := key_loop xs (done := 0) (acc := 0) srcLow srcHi
    (by simp only [len,Nat.zero_add]; exact le_rfl) (by simp) data dataWidth (len.symm ▸ start)
  have state := kept stay (kept frame c)
  have strideBound : 3*n ≤ p.indexA a :=
    (Nat.le_mul_of_pos_left (3*n) (show 0 < p.slots a by unfold Prices.slots; omega)).trans (Nat.le_add_left ..)
  have cnt : liveCount j-idx = left+1 := by unfold left; omega
  obtain ⟨tail,tf,wk,wi,src',dst',id',count'⟩ := index_store dstLo dstHi state.target state.source state.bank.stride
    state.id (cnt ▸ state.left) packed state.bank.descriptor.one state.bank.descriptor.two
    (Write.addrWidth (p.window a) (by dsimp [src,idx] at srcHi; omega)) (Write.addrWidth (p.window a) (strideBound.trans hi.le))
    (slots_width p a (active.le.trans lg.live_bounds.2))
    (slots_width p a (show left+1 ≤ p.slots a by rw [← cnt]; exact (Nat.sub_le ..).trans lg.live_bounds.2))
    (record_words lg (List.mem_ofFn.mpr ⟨i,rfl⟩)).1
  have subTail : (({34,36,37,38,45} : Finset ℕ) ∪ {dst,dst+1}) ⊆ indexWrites p a idx (idx+1) :=
    Finset.union_subset_union (by decide) (fun r hr => by simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at hr ⊢; omega)
  have keep (r : ℕ) (hr : (4 ≤ r ∧ r ≤ 15) ∨ (21 ≤ r ∧ r ≤ 29) ∨ r = 42) :
      (evalBlock indexRecordEnd u) r = u r := tf r (by simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]; omega)
  have srcAddr : src+3*a.n = keyBase p a (j.first+(idx+1)) := by unfold src keyBase; rw [← Nat.add_assoc,row_next]; omega
  exact ⟨_,3+(k+7),head.seq (inner.seq tail),by rw [len] at paid; omega,
    ((frame.trans stay).mono ((by decide : keyRegisters ⊆ indexRegs).trans Finset.subset_union_left)).trans (tf.mono subTail),
    ⟨state.bank.keep (fun r h => keep r (by omega)),
      ⟨(keep 28 (by decide)).trans state.keySetup.shift,(keep 29 (by decide)).trans state.keySetup.radix,
        (keep 42 (by decide)).trans state.keySetup.high⟩,
      srcAddr ▸ src', (show dst+2 = bufferA p a+2*(idx+1) by dsimp [dst]; omega) ▸ dst', id', count'⟩,
    ⟨wk,wi,trivial⟩⟩

end LinftySVP.Layered.Enumeration.Impl.Radix
