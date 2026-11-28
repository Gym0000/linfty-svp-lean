import LinftySVP.Layered.Enumeration.Impl.Radix.IndexSlots

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Radix
open Algorithm Structured
open LinftySVP.Layered.Main (Input ctl)
open Main.Impl.Kit
open Main.Impl.Terminal.Packet (Stored)
open Main.Impl.Terminal.Directory.Sort (Pairs)

set_option linter.unusedSimpArgs false

def indexRegs : Finset ℕ := Finset.range 39 ∪ {45,256}

def indexWrites (p : Prices) (a : Input) (i stop : ℕ) :=
  indexRegs ∪ Finset.Ico (bufferA p a+2*i) (bufferA p a+2*stop)

theorem indexWrites_mono {p : Prices} {a : Input} {i j stop end_ : ℕ}
    (hl : i ≤ j) (hr : stop ≤ end_) : indexWrites p a j stop ⊆ indexWrites p a i end_ := by
  intro x; simp only [indexWrites,Finset.mem_union,Finset.mem_Ico]
  exact fun h => h.imp_right fun h' => by omega

theorem indexWrites_sort {p : Prices} {a : Input} {i stop : ℕ} (cap : stop ≤ p.slots a) :
    indexWrites p a i stop ⊆ sortFootprint p a := by
  have b := buffers_bounds p a
  intro x
  simp only [indexWrites,indexRegs,sortFootprint,Finset.mem_union,Finset.mem_Ico,Finset.mem_range,
    Finset.mem_insert,Finset.mem_singleton]
  omega

structure IndexCursor (p : Prices) (a : Input) (j : Journal a.n) (i : ℕ) (m : Memory) : Prop where
  bank : JournalBank p a j m
  keySetup : KeySetup p a m
  source : m 34 = keyBase p a (j.first+i)
  target : m 36 = ((bufferA p a+2*i : ℕ) : ℤ)
  id : m 37 = i
  left : m 38 = ((liveCount j-i : ℕ) : ℤ)

theorem IndexCursor.keep {p : Prices} {a : Input} {j : Journal a.n} {i : ℕ} {m u : Memory}
    (b : IndexCursor p a j i m)
    (keep : ∀ k, (4 ≤ k ∧ k ≤ 15) ∨ (21 ≤ k ∧ k ≤ 24) ∨ k = 28 ∨ k = 29 ∨ k = 34 ∨
      k = 36 ∨ k = 37 ∨ k = 38 ∨ k = 42 → u k = m k) : IndexCursor p a j i u :=
  ⟨b.bank.keep (fun k hk => keep k (by omega)),
    ⟨(keep 28 (by decide)).trans b.keySetup.shift,(keep 29 (by decide)).trans b.keySetup.radix,
      (keep 42 (by decide)).trans b.keySetup.high⟩,
    (keep 34 (by decide)).trans b.source,(keep 36 (by decide)).trans b.target,
    (keep 37 (by decide)).trans b.id,(keep 38 (by decide)).trans b.left⟩

theorem cursor_start {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    (b : JournalBank p a j m) (k : KeySetup p a m) (l : IndexLayout p a m) (lg : LogData p a j m) :
    let u := evalBlock indexStartOps m
    Steps (p.window a) (block indexStartOps) m u 6 ∧
    SameOutside ({34,36,37,38} : Finset ℕ) m u ∧ IndexCursor p a j 0 u := by
  have hi := window_low p a; have used := lg.first_lt.le.trans lg.room
  have wi := (p.handle_addresses_lt a).2.1; have v := (p.handle_addresses_lt a).2.2.2.1
  have r0 := slot_le p a j.first used; have link := log_index p a; have bv := buffers_bounds p a
  have w1 := slots_width p a used; have wl := slots_width p a lg.live_bounds.2
  have w0 := literal_width p a (i := 0) (by decide)
  have wB := Write.addrWidth (p.window a) (show bufferA p a ≤ (p.window a).hi by omega)
  have woff := Write.addrWidth (p.window a) ((Nat.le_add_left (j.first*(3*a.n)) (rowsBase p a)).trans (r0.trans wi.le))
  have wr := Write.addrWidth (p.window a) (r0.trans wi.le)
  have wbase := Write.addrWidth (p.window a) (link.trans wi.le)
  have dstRoom := vector_le p a 1 (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_right ..))
  have wvec : bits ((2*a.n : ℕ) : ℤ) ≤ ((p.window a).env 0).width :=
    Write.addrWidth _ (by unfold vectorBase at dstRoom; simp only [Nat.one_mul] at dstRoom; omega)
  have wstride : bits ((3*a.n : ℕ) : ℤ) ≤ ((p.window a).env 0).width :=
    Write.addrWidth _ ((Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) (Nat.le_add_right ..))).trans
      ((Nat.le_add_left _ (rowsBase p a)).trans wi.le))
  have e1 : (j.first : ℤ)*((3*a.n : ℕ) : ℤ) = ((j.first*(3*a.n) : ℕ) : ℤ) := (Int.natCast_mul ..).symm
  have e2 : (rowsBase p a : ℤ)+((j.first*(3*a.n) : ℕ) : ℤ) = (rowBase p a j.first : ℤ) := (Int.natCast_add ..).symm
  have e3 : (rowBase p a j.first : ℤ)+((2*a.n : ℕ) : ℤ) = (keyBase p a j.first : ℤ) := (Int.natCast_add ..).symm
  have r15 := b.rows; have r21 := b.first; have r22 := b.live
  have r23 := b.vectorWords; have r24 := b.stride; have r25 := l.bufA; have r5 := b.descriptor.zero
  have f : SameOutside ({34,36,37,38} : Finset ℕ) m (evalBlock indexStartOps m) :=
    evalBlock_frame (by unfold indexStartOps; ram_eval)
  refine ⟨Steps.block _ ?_,f,⟨b.keep (fun i hi => f i (by simp; omega)),
    ⟨(f 28 (by decide)).trans k.shift,(f 29 (by decide)).trans k.radix,(f 42 (by decide)).trans k.high⟩,
    ?_,?_,?_,?_⟩⟩
  · ram_step [indexStartOps,r5,r15,r21,r22,r23,r24,r25,e1,e2,w1,wl,w0,wB,woff,wr,wbase,wvec,wstride]
  all_goals ram_step [indexStartOps,r5,r15,r21,r22,r23,r24,r25,e1,e2,e3,Nat.add_zero,Nat.mul_zero,Nat.sub_zero]

theorem key_start {p : Prices} {a : Input} {j : Journal a.n} {i : ℕ} {m : Memory}
    (c : IndexCursor p a j i m)
    (src : keyBase p a (j.first+i) ≤ (p.window a).hi) :
    let v := evalBlock indexRecordStart m
    Steps (p.window a) (block indexRecordStart) m v 3 ∧
    SameOutside keyRegisters m v ∧ KeyCursor p a v (keyBase p a (j.first+i)) a.n 0 := by
  have cap := window_low p a; have ws := Write.addrWidth (p.window a) src
  have wn : bits (a.n : ℤ) ≤ ((p.window a).env 0).width := p.handle_bits_zero a (by simp [Prices.handle])
  have w0 := literal_width p a (i := 0) (by decide)
  have zero := c.bank.descriptor.zero; have one := c.bank.descriptor.one
  have n := c.bank.descriptor.dimension; have at_ := c.source
  have shift := c.keySetup.shift; have base := c.keySetup.radix
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := indexRecordStart) (by unfold indexRecordStart keyRegisters; ram_eval),⟨?_,?_,?_,?_,?_,?_⟩⟩
  · ram_step [indexRecordStart,zero,n,at_,ws,wn,w0]
  all_goals ram_step [indexRecordStart,zero,one,n,at_,shift,base]

end LinftySVP.Layered.Enumeration.Impl.Radix
