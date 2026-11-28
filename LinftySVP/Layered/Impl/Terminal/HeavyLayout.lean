import LinftySVP.Layered.Impl.Terminal.Heavy
import LinftySVP.Search.PrefixRuntimeMath

/-! Fixed-pitch rows and link addresses of the terminal binary table. For
an aligned prefix the physical zero-child index drops exactly one mask digit.
Every successful rank is thereby an original stable bucket ID. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy
open Algorithm Structured Kit Search PrefixRuntimeScheduler Moments

structure Arena where
  depth : ℕ
  totalRight : ℕ
  counts : ℕ
  links : ℕ
  offsets : ℕ
  ids : ℕ

def Arena.pitch (a : Arena) := 2^a.depth
def Arena.countAt (a : Arena) (k i : ℕ) := a.counts+k*a.pitch+i
def Arena.linkAt (a : Arena) (k i : ℕ) := a.links+3*(k*a.pitch+i)

def Arena.Fits (a : Arena) (w : Window) :=
  256 < a.links ∧ a.links+3*((a.depth+1)*a.pitch) ≤ w.hi ∧
  256 < a.ids ∧ a.ids+a.totalRight ≤ w.hi

def firstIndex (stride idx : ℕ) := idx/(2*stride)*(2*stride)+idx%stride

theorem firstIndex_eq {stride off tail : ℕ} (b : Fin 2) (pos : 0 < stride)
    (align : 2*stride ∣ off) (lt : tail < stride) :
    firstIndex stride (off+(b.val*stride+tail)) = off+tail := by
  obtain ⟨k,rfl⟩ := align
  have within : b.val*stride+tail < 2*stride := by fin_cases b <;> simp <;> omega
  have div : (2*stride*k+(b.val*stride+tail))/(2*stride) = k := by
    rw [Nat.mul_add_div (by omega : 0 < 2*stride),Nat.div_eq_of_lt within,Nat.add_zero]
  have eo : 2*stride*k = (2*k)*stride := by ring
  unfold firstIndex
  rw [div,eo]
  simp [Nat.add_mod,Nat.mod_eq_of_lt lt]
  ring

private def counts {N n : ℕ} (t : FiniteTable 2 (List (Fin N)) n) := FiniteTable.map List.length t

def CountRows (a : Arena) (m : Memory) {n : ℕ} (t : FiniteTable 2 (List (Fin a.totalRight)) n)
    (off : ℕ) : Prop := ∀ k ≤ n, ∀ i < 2^n,
  let value := layerValues 2 (tableValues (counts t)) k i
  m (a.countAt k (off+i)) = (value : ℤ) ∧ value ≤ a.totalRight

def StableBuckets (a : Arena) (m : Memory) {n : ℕ} (t : FiniteTable 2 (List (Fin a.totalRight)) n)
    (off : ℕ) : Prop := ∀ b : ClassVector 2 n,
  let bucket := FiniteTable.lookup t b
  ∃ start : ℕ, m (a.offsets+(off+b.code.val)) = start ∧ start+bucket.length ≤ a.totalRight ∧
    ∀ i : Fin bucket.length, m (a.ids+(start+i.val)) = (bucket[i.val].val : ℤ)

structure Links (a : Arena) (m : Memory) : Prop where
  leaves : ∀ i < a.pitch, m (a.linkAt 0 i) = (a.ids : ℤ)+m (a.offsets+i)
  layer : ∀ k < a.depth, ∀ i < a.pitch, let first := firstIndex (2^k) i
    m (a.linkAt (k+1) i) = m (a.countAt k first) ∧
    m (a.linkAt (k+1) i+1) = (a.linkAt k first : ℤ) ∧
    m (a.linkAt (k+1) i+2) = (a.linkAt k (first+2^k) : ℤ)

private theorem sub_rows {a : Arena} {m : Memory} {n off : ℕ}
    {t : FiniteTable 2 (List (Fin a.totalRight)) (n+1)} (h : CountRows a m t off) (b : Fin 2) :
    CountRows a m t[b.val] (off+b.val*2^n) := by
  intro k hk i hi
  have full : b.val*2^n+i < 2^(n+1) := by rw [pow_succ]; fin_cases b <;> simp <;> omega
  have read := h k (by omega) _ full
  dsimp only at read ⊢
  rw [layers_shift 2 n b.val _ (by decide) k hk i hi] at read
  have sub (x : ℕ) (hx : x ≤ i) : tableValues (counts t) (b.val*2^n+x) = tableValues (counts t[b.val]) x := by
    simpa [counts,FiniteTable.map] using tableValues_row (counts t) b x (by omega)
  rw [layers_congr 2 k _ _ (by decide) i sub] at read
  simpa only [Nat.add_assoc] using read

private theorem sub_buckets {a : Arena} {m : Memory} {n off : ℕ}
    {t : FiniteTable 2 (List (Fin a.totalRight)) (n+1)} (h : StableBuckets a m t off) (b : Fin 2) :
    StableBuckets a m t[b.val] (off+b.val*2^n) := by
  intro v
  obtain ⟨start,ptr,room,elements⟩ := h (.cons b v)
  refine ⟨start,by simpa [ClassVector.code,Nat.add_assoc] using ptr,room,fun i => elements i⟩

private theorem node_room {a : Arena} {w : Window} (fit : a.Fits w) {k i : ℕ}
    (hk : k ≤ a.depth) (hi : i < a.pitch) :
    256 < a.linkAt k i ∧ a.linkAt k i+2 < w.hi := by
  have le := Nat.mul_le_mul_right a.pitch (Nat.succ_le_succ hk)
  change (k+1)*a.pitch ≤ (a.depth+1)*a.pitch at le
  simp only [Nat.add_mul,Nat.one_mul] at le
  unfold Arena.linkAt
  obtain ⟨lb,cap,_⟩ := fit
  rw [Nat.add_mul,Nat.one_mul] at cap
  omega

private theorem at_count {a : Arena} {m : Memory} {n off : ℕ}
    {t : FiniteTable 2 (List (Fin a.totalRight)) n} (h : CountRows a m t off) (u : ClassVector 2 n) :
    m (a.countAt n (off+u.code.val)) = (Retrieval.count (buildPackedQueryTree t) u : ℤ) ∧
      Retrieval.count (buildPackedQueryTree t) u ≤ a.totalRight := by
  have word := h n le_rfl u.code.val u.code.isLt
  rw [full_layers_lookup (by decide : 0 < 2)] at word
  rw [Retrieval.count_build,length_tableReport]
  simpa only [counts,FiniteTable.lookup_sumAll] using word

theorem stored_of_layers {a : Arena} {w : Window} {m : Memory}
    (fit : a.Fits w) (fields : Links a m) {n off : ℕ} (t : FiniteTable 2 (List (Fin a.totalRight)) n)
    (u : ClassVector 2 n) (hd : n ≤ a.depth) (cap : off+2^n ≤ a.pitch) (align : 2^n ∣ off)
    (rows : CountRows a m t off) (buckets : StableBuckets a m t off) :
    Stored w m (buildPackedQueryTree t) u (a.linkAt n (off+u.code.val)) := by
  induction u generalizing off with
  | nil =>
    obtain ⟨start,hr,hs,ids⟩ := buckets .nil
    have ix : off < a.pitch := by simpa using cap
    have room := node_room fit hd ix
    have begin := fields.leaves off ix
    change m (a.offsets+(off+0)) = start at hr
    simp only [Nat.add_zero] at hr
    rw [hr,← Nat.cast_add] at begin
    have ia := fit.2.2
    change Bucket w m (a.linkAt 0 (off+0)) t
    rw [Nat.add_zero]
    exact ⟨room.1,by omega,⟨a.ids+start,begin,by omega,by change start+t.length ≤ a.totalRight at hs; omega,
      fun i => by rw [Nat.add_assoc]; exact ids i⟩⟩
  | @cons n b u ih =>
    let i := off+(.cons b u : ClassVector 2 (n+1)).code.val
    let j := off+u.code.val
    have ir : i < a.pitch := (Nat.add_lt_add_left (ClassVector.cons b u).code.isLt off).trans_le cap
    have jr : j+2^n < a.pitch := by
      have lo := u.code.isLt
      dsimp [j]; rw [pow_succ] at cap; omega
    have rr := node_room fit hd ir
    have links := fields.layer n (by omega) i ir
    have first : firstIndex (2^n) i = j := firstIndex_eq b (by positivity)
      (by simpa only [← pow_succ'] using align) u.code.isLt
    rw [first] at links
    have sub (d : Fin 2) : Stored w m (buildPackedQueryTree t[d.val]) u
        (a.linkAt n (off+d.val*2^n+u.code.val)) := by
      apply ih _ (by omega) _ _ (sub_rows rows d) (sub_buckets buckets d)
      · rw [pow_succ] at cap
        fin_cases d <;> simp <;> omega
      · exact dvd_add ((pow_dvd_pow 2 (by omega : n ≤ n+1)).trans align) (dvd_mul_left ..)
    have zero := sub 0
    have one := sub 1
    have count0 := at_count (sub_rows rows (0 : Fin 2)) u
    simp only [Fin.val_zero,Nat.zero_mul,Nat.add_zero] at zero count0
    simp only [Fin.val_one,Nat.one_mul] at one
    have q0 := node_room fit (show n ≤ a.depth by omega) (show j < a.pitch by omega)
    have q1 := node_room fit (show n ≤ a.depth by omega) jr
    have bound := fit.2.2.2
    simp only [Stored,buildPackedQueryTree,Vector.getElem_map]
    refine ⟨a.linkAt n j,a.linkAt n (j+2^n),⟨rr.1,rr.2,links.1.trans count0.1,links.2.1,links.2.2,
      count0.2.trans (by omega),by omega,by omega⟩,zero,?_⟩
    simpa only [j,Nat.add_right_comm off (2^n)] using one

end LinftySVP.Layered.Main.Impl.Terminal.Heavy
