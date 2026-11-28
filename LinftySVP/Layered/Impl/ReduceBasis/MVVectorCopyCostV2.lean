import LinftySVP.Layered.Impl.ReduceBasis.MVSortMergeCostV2
import LinftySVP.Layered.Impl.ReduceBasis.MVLoopTariffV2
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumCollect

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

/-- The actual compact-vector copy needs no precondition on destination
contents. Overlap and the null source are both included in its step count. -/
theorem copyZ_count {d : ℕ} (dst src : R) (dp sp : ℕ) (u : Memory) (high : 257<dp) (source : sp=0 ∨ 257<sp)
    (dh : 120≤dst.val) (sh : 120 ≤ src.val) (dest : u dst.val=(dp : ℤ)) (ptr : u src.val=(sp : ℤ))
    (dim : u rank.val=(d : ℤ)) (lit : Literals u) : Executed.count (copyZ dst src) u ≤ 5+11*d := by
  let P (_ : ℕ) (v : Memory) := v dst.val=(dp : ℤ) ∧ v src.val=(sp : ℤ)
  let W := insert (118 : ℕ) (locals 50) ∪ words dp d
  have free (x : ℕ) (possible : x=116 ∨ x=117 ∨ x=45) : x∉W := by
    rcases possible with rfl|rfl|rfl <;> simp [W,locals,words,show ctl=256 from rfl] <;> omega
  have untouched (x : R) (lo : 120≤x.val) : x.val∉W := by
    have lt := x.isLt; simp [W,locals,words,show ctl=256 from rfl]; omega
  have stable (k : ℕ) {a b : Memory} (fr : SameOutside (cursors 116 117) a b) (h : P k a) : P k b :=
    ⟨(fr _ (by have := dst.isLt; simp [cursors,show ctl=256 from rfl]; omega)).trans h.1,
      (fr _ (by have := src.isLt; simp [cursors,show ctl=256 from rfl]; omega)).trans h.2⟩
  apply Executed.times_const (P := P) (D := W) 6 (by decide) (by decide) (by decide) (by decide)
    (free _ (by decide)) (free _ (by decide)) (free _ (by decide)) stable _ u ⟨dest,ptr⟩ dim lit.1 lit.2.1
  intro i a h ix _ _
  obtain ⟨b,get,fr,_⟩ := getZ_path 118 src 116 a sp i.val source h.2 ix
  have sub : insert (118 : ℕ) (locals 50) ⊆ W := Finset.subset_union_left
  have pB := (fr _ (fun h => untouched dst dh (sub h))).trans h.1
  obtain ⟨v,set,written,_⟩ := setZ_path dst 116 118 b dp i.val (b 118) pB
    ((fr _ (by decide)).trans ix) rfl (by decide)
  have cells : ({48,dp+i.val} : Finset ℕ)⊆W := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|h
    · exact sub (by decide)
    · obtain rfl : x=dp+i.val := Finset.mem_singleton.mp h
      exact Finset.mem_union_right _ (by simp [words,i.isLt])
  have f := (fr.mono sub).trans (written.mono cells)
  have path := get.seq set
  exact ⟨v,path,f,⟨(f _ (untouched dst dh)).trans h.1,(f _ (untouched src sh)).trans h.2⟩,
    Executed.straight_bound path (k := 6) (by rfl)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
