import LinftySVP.Layered.Enumeration.Impl.Radix.Setup
import LinftySVP.Layered.Enumeration.Impl.Radix.Sort
import LinftySVP.Layered.Enumeration.Impl.Radix.Handoff

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Radix
open Algorithm Structured
open LinftySVP.Layered.Main (Input ctl)
open Main.Impl.Kit Main.Model
open Main.Impl.Terminal (vector_length)
open Main.Impl.Terminal.Directory.Sort (Pairs)
open Main.Impl.Terminal.Packet (Stored)
open Search.Terminal.Radix (Record)

set_option linter.unusedSimpArgs false

def scanWrites (p : Prices) (a : Input) (i stop : ℕ) :=
  Finset.range 257 ∪ Finset.Ico (vectorBase p a i) (vectorBase p a stop)

theorem scan_mono {p : Prices} {a : Input} {i j stop end_ : ℕ}
    (hl : i ≤ j) (hr : stop ≤ end_) : scanWrites p a j stop ⊆ scanWrites p a i end_ := by
  have lo := Nat.mul_le_mul_right (2*a.n) hl; have hi := Nat.mul_le_mul_right (2*a.n) hr
  intro x; simp only [scanWrites,vectorBase,Finset.mem_union,Finset.mem_Ico,Finset.mem_range]; omega

theorem scan_regs {p : Prices} {a : Input} {i stop : ℕ} :
    Finset.range 257 ⊆ scanWrites p a i stop := Finset.subset_union_left

theorem scan_window {p : Prices} {a : Input} {i stop : ℕ} (cap : stop ≤ p.slots a) :
    scanWrites p a i stop ⊆ Finset.range (p.window a).hi := by
  have h := vector_le p a stop cap; have lo := window_low p a
  intro x; simp only [scanWrites,Finset.mem_union,Finset.mem_Ico,Finset.mem_range]; omega

theorem not_scan_below {p : Prices} {a : Input} {i stop x : ℕ}
    (lo : 256 < x) (hi : x < vectorBase p a i) : x ∉ scanWrites p a i stop := by
  simp only [scanWrites,Finset.mem_union,Finset.mem_range,Finset.mem_Ico]; omega

structure CompactCursor (p : Prices) (a : Input) (j : Journal a.n) (m : Memory)
    (src count left : ℕ) (prev : ℤ) : Prop where
  regs : JournalBank p a j m
  src : m 30 = src
  prev : m 35 = prev
  written : m 36 = count
  dst : m 37 = vectorBase p a count
  left : m 38 = left

theorem CompactCursor.keepRegs {p : Prices} {a : Input} {j : Journal a.n} {m u : Memory}
    {src count left : ℕ} {prev : ℤ} (h : CompactCursor p a j m src count left prev)
    (f : ∀ i, (4 ≤ i ∧ i ≤ 15) ∨ (21 ≤ i ∧ i ≤ 24) ∨ i = 30 ∨ (35 ≤ i ∧ i ≤ 38) → u i = m i) :
    CompactCursor p a j u src count left prev :=
  ⟨h.regs.keep (fun i h => f i (by omega)),(f 30 (by decide)).trans h.src,
    (f 35 (by decide)).trans h.prev,(f 36 (by decide)).trans h.written,
    (f 37 (by decide)).trans h.dst,(f 38 (by decide)).trans h.left⟩

theorem CompactCursor.keep {p : Prices} {a : Input} {j : Journal a.n} {m u : Memory}
    {src count left : ℕ} {prev : ℤ} (h : CompactCursor p a j m src count left prev)
    (f : ∀ i, i < 39 → u i = m i) : CompactCursor p a j u src count left prev :=
  h.keepRegs (fun i _ => f i (by omega))

theorem ctrl_keeps {m : Memory} (i : ℕ) (hi : i < 256) : m.update ctl 1 i = m i := by
  simp only [Finsupp.update_apply,show ctl = 256 by rfl,ite_eq_right (Nat.ne_of_lt hi)]

/-- Factoring the signed bound here keeps it independent of the arena size. -/
theorem keyDiff_width (p : Prices) (a : Input) {key prev : ℤ}
    (hk : 0 ≤ key ∧ key < (2 : ℤ)^p.keyWidth a)
    (hp : -1 ≤ prev ∧ prev < (2 : ℤ)^p.keyWidth a) :
    bits (key-prev) ≤ ((p.window a).env 0).width := by
  have below : |key-prev| ≤ (2 : ℤ)^p.keyWidth a := abs_le.mpr ⟨by omega,by omega⟩
  rw [← Int.natCast_natAbs] at below
  exact width_pow_bound p a (by exact_mod_cast below)

theorem pair_path {p : Prices} {a : Input} {m : Memory} {src : ℕ} {prev : ℤ} {x : Record}
    (low : 264 < src) (top : src+2 ≤ (p.window a).hi)
    (ptr : m 30 = src) (one : m 6 = 1) (pval : m 35 = prev)
    (key : m src = x.key) (id : m (src+1) = x.id)
    (widthKey : bits x.key ≤ ((p.window a).env 0).width)
    (widthId : bits x.id ≤ ((p.window a).env 0).width)
    (widthPrev : bits prev ≤ ((p.window a).env 0).width) :
    let u := evalBlock readPairOps m
    Steps (p.window a) (block readPairOps) m u 4 ∧
    SameOutside ({31,32,33} : Finset ℕ) m u ∧
    u 31 = x.key-prev ∧ u 32 = x.key ∧ u 33 = x.id := by
  have reg := window_low p a
  have a1 : (src : ℤ)+1 = (src+1 : ℕ) := (Int.natCast_add src 1).symm
  have addr : ((src : ℤ)+1).toNat = src+1 := (congrArg Int.toNat a1).trans (Int.toNat_natCast _)
  have ns : src+1 ≠ 32 := by omega
  have nd : src+1 ≠ 33 := by omega
  have addrWidth := Write.addrWidth (p.window a) (show src ≤ (p.window a).hi by omega)
  have nextWidth : bits ((src : ℤ)+1) ≤ ((p.window a).env 0).width := by rw [a1]; exact Write.addrWidth _ (by omega)
  have w1 := literal_width p a (i := 1) (by decide)
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := readPairOps) ?_,?_⟩
  all_goals unfold readPairOps; ram_eval

theorem start_compact_path {p : Prices} {a : Input} {j : Journal a.n} {m : Memory} {src : ℕ}
    (bk : JournalBank p a j m) (sort : SortedData p a j src m)
    (capacity : liveCount j ≤ p.slots a) :
    let u := evalBlock compactStartOps m
    Steps (p.window a) (block compactStartOps) m u 7 ∧
    SameOutside (Finset.range 39) m u ∧ CompactCursor p a j u src 0 (liveCount j) (-1) := by
  have lo := log_low p a; have ai := log_index p a; have hi := window_low p a
  have iv := (p.handle_addresses_lt a).2.2.2.1; have b := sort.bounds capacity
  have at_ := sort.frame; have src_ := sort.ptr
  have v := bk.descriptor.vectors; have z := bk.descriptor.zero; have t := bk.descriptor.two; have live := bk.live
  have wi := Write.addrWidth (p.window a) (p.handle_addresses_lt a).2.1.le
  have wy := Write.addrWidth (p.window a) iv.le; have wc := slots_width p a capacity
  have ws := Write.addrWidth (p.window a) ((Nat.le_add_right src (2*liveCount j)).trans (b.2.trans iv.le))
  have w1 : bits (-1) ≤ ((p.window a).env 0).width := literal_width p a (i := 1) (by decide)
  have w0 := literal_width p a (i := 0) (by decide); have w2 := literal_width p a (i := 2) (by decide)
  have w14 := literal_width p a (i := 14) (by decide)
  have add14 : (p.indexA a : ℤ)+14 = (p.indexA a+14 : ℕ) := (Int.natCast_add _ 14).symm
  have addr : ((p.indexA a : ℤ)+14).toNat = p.indexA a+14 := (congrArg Int.toNat add14).trans (Int.toNat_natCast _)
  have maxAddr : p.indexA a+14 < (p.window a).hi :=
    (((Nat.add_le_add_left (by decide : 14 ≤ 44) _).trans b.1).trans ((Nat.le_add_right src _).trans b.2)).trans_lt iv
  have wa : bits ((p.indexA a : ℤ)+14) ≤ ((p.window a).env 0).width := by rw [add14]; exact Write.addrWidth _ maxAddr.le
  have ne30 : p.indexA a+14 ≠ 30 :=
    ((by decide : 30 ≤ 264).trans_lt ((lo.trans_le ((Nat.le_add_right _ 4).trans ai)).trans_le (Nat.le_add_right _ _))).ne'
  have outBase : (p.vectors a : ℤ)+2 = (vectorBase p a 0 : ℤ) := by
    simp only [vectorBase,Nat.zero_mul,Nat.add_zero,Int.natCast_add,Nat.cast_ofNat]
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := compactStartOps) (by unfold compactStartOps; ram_eval),⟨?_,?_,?_,?_,?_,?_⟩⟩
  · ram_step [compactStartOps,addr,ne30,at_,src_,v,z,t,live,wi,wy,wc,ws,w1,w0,w2,w14,wa,maxAddr]
  · refine bk.keep fun i ih => ?_
    have ne30 : i ≠ 30 := by omega
    have ne35 : i ≠ 35 := by omega
    have ne36 : i ≠ 36 := by omega
    have ne37 : i ≠ 37 := by omega
    have ne38 : i ≠ 38 := by omega
    unfold compactStartOps; ram_eval
  all_goals ram_step [compactStartOps,addr,ne30,at_,src_,v,z,t,live,outBase]

end LinftySVP.Layered.Enumeration.Impl.Radix
