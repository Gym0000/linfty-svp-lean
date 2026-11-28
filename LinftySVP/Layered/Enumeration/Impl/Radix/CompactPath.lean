import LinftySVP.Layered.Enumeration.Impl.Radix.CompactScan
import LinftySVP.Layered.Enumeration.Impl.Radix.Budget

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Radix
open Algorithm Structured
open LinftySVP.Layered.Main (Input Window)
open Main.Impl.Kit
open Main.Impl.Terminal.Directory.Sort (Pairs)
open Main.Impl.Terminal.Packet (Stored)
open Search.Terminal.Radix (Record rounds rounds_length rounds_perm)

set_option linter.unusedSimpArgs false

private theorem compact_headers {w : Window} {p n k : ℕ} {m : Memory}
    (lo : 264 < p) (hi : p+2 ≤ w.hi)
    (base : m 14 = p) (dim : m 10 = n) (count : m 36 = k) (one : m 6 = 1)
    (wn : bits (n : ℤ) ≤ (w.env 0).width) (wk : bits (k : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock compactEndOps m
    Steps w (block compactEndOps) m u 3 ∧
      SameOutside ({45,p,p+1} : Finset ℕ) m u ∧ u p = n ∧ u (p+1) = k := by
  have e : (p : ℤ)+1 = (p+1 : ℕ) := (Int.natCast_add p 1).symm
  have e' : ((p : ℤ)+1).toNat = p+1 := (congrArg Int.toNat e).trans (Int.toNat_natCast _)
  have wp := Write.addrWidth w (show p ≤ w.hi by omega)
  have wp' : bits ((p : ℤ)+1) ≤ (w.env 0).width := by rw [e]; exact Write.addrWidth w (by omega)
  have w1 : bits 1 ≤ (w.env 0).width := Write.addrWidth w (show 1 ≤ w.hi by omega)
  have i14 : 14 ≠ p := by omega
  have i6 : 6 ≠ p := by omega
  have i36 : 36 ≠ p := by omega
  have i45 : p ≠ 45 := by omega
  have j45 : p+1 ≠ 45 := by omega
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := compactEndOps) ?_,?_⟩
  all_goals unfold compactEndOps; ram_eval

theorem compact_path (p : Prices) (a : Input) (j : Journal a.n) (m : Memory) (src : ℕ)
    (d : Descriptor p a m) (lg : LogData p a j m) (sorted : SortedData p a j src m) :
    ∃ u k, Steps (p.window a) compactText m u k ∧ k ≤ compactOps a.n (liveCount j) ∧
      SameOutside (Finset.range (p.window a).hi) m u ∧ u 14 = p.vectors a ∧ u 5 = 0 ∧
      Write.VectorArena (p.vectors a) a.n (ordered a j.active) u := by
  have hlog := log_low p a; have hwin := window_low p a
  have la : 264 < p.indexA a := hlog.trans_le ((Nat.le_add_right _ 4).trans (log_index p a))
  have hl := lg.live_bounds.2; have bounds := sorted.bounds hl
  obtain ⟨r,rf,b⟩ := descriptor_path d
  obtain ⟨q,qf,bank⟩ := journal_path b (lg.keep fun i hi _ => rf i (by simp; omega))
  let v := evalBlock journalOps (evalBlock descriptorOps m)
  have loSrc : 264 < src := la.trans_le ((Nat.le_add_right _ 44).trans bounds.1)
  let xs := rounds (p.keyWidth a) (records p a j)
  have len : xs.length = liveCount j := (rounds_length ..).trans (records_length ..)
  have s' : SortedData p a j src v :=
    ⟨sorted.source,((rf.trans qf) 244 (by decide)).trans sorted.frame,
      ((rf.trans qf) _ (by simp; omega)).trans sorted.ptr,
      sorted.data.keep fun i hi _ => (rf.trans qf) i (by simp; omega)⟩
  obtain ⟨head,hf,cur⟩ := start_compact_path bank s' hl
  let z := evalBlock compactStartOps v
  have fresh : SameOutside (Finset.range 39) m z := ((rf.trans qf).mono (by decide)).trans hf
  obtain ⟨t,k,run,paid,frame,⟨_,after⟩,stored⟩ := compact_loop xs
    (lg.keep fun i hi _ => fresh i (by simp; omega))
    (fun _ h => (rounds_perm ..).mem_iff.mp h)
    ⟨le_rfl,lt_trans (by decide) (pow_pos (by decide) _)⟩ loSrc (len.symm ▸ bounds.2)
    (by rw [Nat.zero_add,len]; exact hl) (sorted.data.keep fun i hi _ => fresh i (by simp; omega)) (len.symm ▸ cur)
  let vs := (dedupAfter (-1) xs).map (vectorOf j)
  have cap : vs.length ≤ p.slots a := by
    change ((dedupAfter (-1) xs).map (vectorOf j)).length ≤ _
    rw [List.length_map]; exact (dedup_sublist (-1) xs).length_le.trans (len ▸ hl)
  have vecAbove : 264 < p.vectors a := loSrc.trans_le ((Nat.le_add_right _ _).trans bounds.2)
  have bnk := after.regs.descriptor
  obtain ⟨tail,tf,dim,count⟩ := compact_headers vecAbove (by rw [arena_eq]; unfold vectorBase; omega)
    bnk.vectors bnk.dimension (by simpa only [Nat.zero_add] using after.written) bnk.one
    (p.handle_bits_zero a (by simp [Prices.handle])) (slots_width p a cap)
  have base0 : vectorBase p a 0 = p.vectors a+2 := by simp [vectorBase]
  have arena : Write.VectorArena (p.vectors a) a.n vs (evalBlock compactEndOps t) :=
    ⟨dim,count,payload_eq vs ▸ fun i hi => (tf (p.vectors a+2+i) (by simp; omega)).trans (by simpa only [base0] using stored i hi)⟩
  exact ⟨_, _, r.seq (q.seq (head.seq (run.seq (tail.seq (Steps.skip _ _))))),
    by unfold compactOps; rw [len] at paid; omega,
    (fresh.mono ((by decide : Finset.range 39 ⊆ Finset.range 257).trans (bank_in_window p a))).trans
      ((frame.mono (scan_window (by simpa only [Nat.zero_add] using cap))).trans
        (tf.mono fun i => by simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_singleton]; rw [arena_eq]; unfold vectorBase; omega)),
    (tf 14 (by simp; omega)).trans bnk.vectors,(tf 5 (by simp; omega)).trans bnk.zero,sorted_dedup_ordered lg ▸ arena⟩

end LinftySVP.Layered.Enumeration.Impl.Radix
