import LinftySVP.Layered.Impl.ReduceBasis.MVRankLayout
import LinftySVP.Layered.Impl.ReduceBasis.MVRankCopy
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerRepresentatives

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def prefixResult {m d} (B : Mat m d) (r : ℕ) (h : r≤d) := C5.rankFacets r (subbasis B r h)
def stepRegs := insert ctl (Finset.Ico 10 240 ∪ Finset.Ico 243 248)
theorem reps_sub : Layer.repsRegs⊆stepRegs := by decide +kernel
theorem reps_preserve_remaining : remaining.val∉Layer.repsRegs := by decide +kernel
def stepArea (p m d : ℕ) := stepRegs ∪ inWindow p m d

structure MatrixData {m d} (B : Mat m d) (p : ℕ) (v : Memory) : Prop where
  high : 257<p
  cells : ∀ (i : Fin m) (j : Fin d), Rational.Pair v (p+i.val*(2*d)+2*j.val) (B i j)
theorem matrix_before {m d} (p : ℕ) (i : Fin m) (j : Fin d) :
    p+i.val*(2*d)+2*j.val+1< savedAt p m d := by
  have room := Nat.mul_le_mul_right (2*d) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at room
  have eq : m*(2*d)=2*m*d := by ring
  have := j.isLt; dsimp [savedAt]; omega

theorem MatrixData.keep {m d B p a b} (h : @MatrixData m d B p a) (fr : SameOutside (stepArea p m d) a b) :
    MatrixData B p b := by
  refine ⟨h.high,fun i j => ?_⟩
  have endAt := matrix_before p i j
  have free (k : ℕ) (lo : p≤k) (up : k< savedAt p m d) : k∉stepArea p m d := Finset.notMem_union.mpr ⟨fun hit => by
    have := (Finset.mem_Ico.mp ((show stepRegs⊆Face.bankArea by decide) hit)).2; have := h.high; omega,
    fun hit => by have := (Finset.mem_Ico.mp hit).1; omega⟩
  exact keepPair fr (free _ (by omega) (by omega)) (free _ (by omega) endAt) (h.cells i j)

structure Frame {m d} (B : Mat m d) (p r : ℕ) (dim : r≤d) (v : Memory) : Prop where
  raw : MatrixData B p v
  rows : v MV.rows.val=(m : ℤ)
  rank : v MV.rank.val=(r : ℤ)
  stride : v MV.stride.val=((2*d : ℕ) : ℤ)
  basis : v MV.basis.val=(p : ℤ)
  old : v saved.val=(savedAt p m d : ℤ)
  arena : v work.val=(workAt p m d : ℤ)
  left : v remaining.val=((d-r : ℕ) : ℤ)
  facets : v MV.facets.val=(savedAt p m d : ℤ)
  count : v MV.count.val=((prefixResult B r dim).out.length : ℤ)
  packed : Packed v (savedAt p m d) (prefixResult B r dim).out
  lit : Literals v

theorem Frame.reset {m d B p r dim v} (h : @Frame m d B p r dim v) : Frame B p r dim (v.update ctl 1) := by
  have f : SameOutside {ctl} v (v.update ctl 1) := (SameOutside.refl _ _).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
  have high : 257< savedAt p m d := by have := h.raw.high; dsimp [savedAt]; omega
  refine ⟨h.raw.keep (f.mono (Finset.singleton_subset_iff.mpr (Finset.mem_union_left _ (by decide)))),
    (f _ (by decide)).trans h.rows,(f _ (by decide)).trans h.rank,(f _ (by decide)).trans h.stride,(f _ (by decide)).trans h.basis,
    (f _ (by decide)).trans h.old,(f _ (by decide)).trans h.arena,(f _ (by decide)).trans h.left,(f _ (by decide)).trans h.facets,
    (f _ (by decide)).trans h.count,h.packed.keep f (by intro i hit; have := (Finset.mem_Ico.mp hit).1; simp [show ctl=256 from rfl]; omega),
    local_literals (f.mono (by decide : ({ctl} : Finset ℕ)⊆locals 50)) h.lit⟩

theorem heap_bounds {p m d r nums : ℕ} (dim : r≤d) (cap : nums≤2^r) :
    let w := workAt p m d
    let cp := Layer.scratch w m r (2^r)
    let head := cp+nums*r
    Layer.repsEnd w m r (2^r)≤limit p m d ∧ Filter.endAt head r (2*nums)≤limit p m d := by
  intro w cp head
  have pow : 2^r≤(2 : ℕ)^d := Nat.pow_le_pow_right (by decide) dim
  have src : cp≤Layer.scratch w m d (2^d) := scratch_mono le_rfl dim pow
  have target := layer_top_mono (a := w) (m := m) le_rfl dim pow
  have rest : Filter.footprint r nums≤Filter.footprint d (2^d) := by unfold Filter.footprint; gcongr <;> omega
  let big := Layer.scratch w m d (2^d)
  let extra := Filter.footprint d (2^d)
  have capTerm : cp+2^r*r≤big+2^d*d := Nat.add_le_add src (Nat.mul_le_mul pow dim)
  have leadTerm : head≤big+2^d*d := Nat.add_le_add src (Nat.mul_le_mul (cap.trans pow) dim)
  have endTerm := Nat.add_le_add leadTerm rest
  have bound : big+2^d*d+extra≤limit p m d := le_max_right ..
  exact ⟨max_le (target.trans (le_max_left ..)) ((capTerm.trans (Nat.le_add_right _ extra)).trans bound),
    (Filter.end_value head r nums) ▸ endTerm.trans bound⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
