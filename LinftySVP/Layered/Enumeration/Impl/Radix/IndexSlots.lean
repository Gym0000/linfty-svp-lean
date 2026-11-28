import LinftySVP.Layered.Enumeration.Impl.Radix.IndexInit

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Radix
open Algorithm Structured
open LinftySVP.Layered.Main (Input)
open Main.Impl.Kit
open Main.Impl.Terminal.Directory.Sort (Pairs)

set_option linter.unusedSimpArgs false

def slotWrites (p : Prices) (a : Input) :=
  ({45,46,240,241,242} : Finset ℕ) ∪ Finset.Ico (p.indexA a) (p.indexA a+44)

structure SortSlots (p : Prices) (a : Input) (j : Journal a.n) (m : Memory) : Prop where
  source : m (p.indexA a+14) = bufferA p a
  temp : m (p.indexA a+31) = bufferB p a
  count : m (p.indexA a+30) = liveCount j
  mask : m (p.indexA a+33) = ((2^p.keyWidth a-1 : ℕ) : ℤ)
  zero : m 240 = 0
  one : m 241 = 1
  two : m 242 = 2

theorem slot_sort {p : Prices} {a : Input} : slotWrites p a ⊆ sortFootprint p a := by
  have g := buffers_bounds p a
  intro i
  simp only [slotWrites,sortFootprint,Finset.mem_union,Finset.mem_Ico,Finset.mem_range,
    Finset.mem_insert,Finset.mem_singleton]
  omega

private theorem slot_block {w : Main.Window} {s bufA bufB count mask : ℕ} {m : Memory}
    (low : 264 < s) (hi : s+44 ≤ w.hi) (ba : bufA ≤ w.hi) (bb : bufB ≤ w.hi)
    (countWord : bits (count : ℤ) ≤ (w.env 0).width)
    (powWord : bits ((mask+1 : ℕ) : ℤ) ≤ (w.env 0).width)
    (maskWord : bits (mask : ℤ) ≤ (w.env 0).width)
    (r244 : m 244 = s) (r25 : m 25 = bufA) (r26 : m 26 = bufB) (r22 : m 22 = count)
    (r6 : m 6 = 1) (r42 : m 42 = ((mask+1 : ℕ) : ℤ)) :
    let u := evalBlock sortSlotOps m
    Steps w (block sortSlotOps) m u 16 ∧
      SameOutside (({45,46,240,241,242} : Finset ℕ) ∪ Finset.Ico s (s+44)) m u ∧
      u (s+14) = bufA ∧ u (s+31) = bufB ∧ u (s+30) = count ∧ u (s+33) = mask ∧
      u 240 = 0 ∧ u 241 = 1 ∧ u 242 = 2 := by
  have wp := Write.addrWidth w (show s ≤ w.hi by omega)
  have wa := Write.addrWidth w ba; have wb := Write.addrWidth w bb
  have l (z : ℤ) (x : ℕ) (e : z = x) (h : x ≤ 44) : bits z ≤ (w.env 0).width := by
    rw [e]; exact Write.addrWidth w (by omega)
  have sw (z : ℤ) (x : ℕ) (e : z = x) (h : x ≤ 44) : bits ((s : ℤ)+z) ≤ (w.env 0).width := by
    rw [e,← Int.natCast_add]; exact Write.addrWidth _ (by omega)
  have adr (z : ℤ) (x : ℕ) (e : z = x) : ((s : ℤ)+z).toNat = s+x := by
    rw [e,← Int.natCast_add,Int.toNat_natCast]
  have dec : ((mask+1 : ℕ) : ℤ)-1 = mask := by omega
  have hne (r i : ℕ) (hr : r ≤ 264) : r ≠ s+i := by omega
  have hne' (r i : ℕ) (hr : r ≤ 264) : s+i ≠ r := by omega
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := sortSlotOps) ?_,?_⟩
  · ram_step [sortSlotOps,adr 14 14 rfl,adr 31 31 rfl,adr 30 30 rfl,adr 33 33 rfl,
      hne,Nat.reduceLeDiff,r244,r25,r26,r22,r6,r42,dec,wp,wa,wb,countWord,powWord,maskWord,
      l 0 0 rfl (by decide),l 1 1 rfl (by decide),l 2 2 rfl (by decide),
      l 14 14 rfl (by decide),l 30 30 rfl (by decide),l 31 31 rfl (by decide),l 33 33 rfl (by decide),
      sw 14 14 rfl (by decide),sw 30 30 rfl (by decide),sw 31 31 rfl (by decide),sw 33 33 rfl (by decide)]
  · ram_step [sortSlotOps,adr 14 14 rfl,adr 31 31 rfl,adr 30 30 rfl,adr 33 33 rfl,
      hne,Nat.reduceLeDiff,r244,r42,r6,dec]
    all_goals first | (apply Or.inl; decide) | (apply Or.inr; omega)
  · ram_step [sortSlotOps,adr 14 14 rfl,adr 31 31 rfl,adr 30 30 rfl,adr 33 33 rfl,
      hne,hne',Nat.reduceLeDiff,Nat.add_left_cancel_iff,r244,r25,r26,r22,r6,r42,dec]

theorem sort_slots_path {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    (b : JournalBank p a j m) (l : IndexLayout p a m) (k : KeySetup p a m)
    (cap : liveCount j ≤ p.slots a) :
    let u := evalBlock sortSlotOps m
    Steps (p.window a) (block sortSlotOps) m u 16 ∧ SameOutside (slotWrites p a) m u ∧
      SortSlots p a j u := by
  have g := buffers_bounds p a
  have low : 264 < p.indexA a := (log_low p a).trans_le ((Nat.le_add_right _ 4).trans (log_index p a))
  have wv := (p.handle_addresses_lt a).2.2.2.1
  have word : (2^p.keyWidth a-1)+1 = 2^p.keyWidth a := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  obtain ⟨run,keep,src,dst,n,mask,z,o,t⟩ := slot_block (w := p.window a) low
    (by omega) (by omega) (by omega) (slots_width p a cap)
    (word.symm ▸ pow_width p a le_rfl) (width_pow_bound p a (Nat.sub_le ..))
    l.frame l.bufA l.bufB b.live b.descriptor.one (word.symm ▸ k.high)
  exact ⟨run,keep,⟨src,dst,n,mask,z,o,t⟩⟩

end LinftySVP.Layered.Enumeration.Impl.Radix
