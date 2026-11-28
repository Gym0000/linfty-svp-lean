import LinftySVP.Layered.Enumeration.Impl.Collect.Publish
import LinftySVP.Layered.Enumeration.Impl.Collect.Preimage

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf.Copy (Stored)
open private Candidate.IntegerPreimage.counted from LinftySVP.Layered.Impl.Candidate

set_option linter.unusedSimpArgs false

private def quotientCells (dst n : ℕ) : Finset ℕ :=
  ({60,61,62,63,256}:Finset ℕ) ∪ Finset.Ico dst (dst+n)

private structure DivideCursor (m : Memory) (src dst left : ℕ) : Prop where
  src : m 60 = src
  dst : m 61 = dst
  left : m 62 = left

private theorem quotientItem_path {W : Window} {m : Memory} {src dst left : ℕ} {z d : ℤ}
    (cur : DivideCursor m src dst (left+1))
    (one : m 4 = 1) (fac : m 54 = d) (data : m src = z)
    (hi : src < W.hi) (room : dst < W.hi) (count : left+1 ≤ W.hi)
    (lo : 257 < src) (dest : 257 < dst) (sep : dst < src)
    (word : bits z ≤ (W.env 0).width) (factor : bits d ≤ (W.env 0).width)
    (out : bits (z/d) ≤ (W.env 0).width) :
    Path W (quotientCells dst 1) (block quotientItem) m 6
      (fun u => DivideCursor u (src+1) (dst+1) left ∧ u dst = z/d) := by
  obtain ⟨r60,r61,r62⟩ := cur
  have hne (r : ℕ) (hr : r ≤ 257) : r ≠ dst := by omega
  apply Path.block (paid := by decide)
  · collect_eval [quotientItem,r60,r61,r62,one,fac,data,hne,Nat.reduceLeDiff,word,factor,out]
  · collect_eval [quotientCells,quotientItem,r61]
  · refine ⟨⟨?_,?_,?_⟩,?_⟩ <;>
      collect_eval [quotientItem,r60,r61,r62,one,fac,data,hne,Nat.reduceLeDiff,(by omega)]

private def QuotientState (m : Memory) (src dst : ℕ) (xs : List ℤ) (d : ℤ)
    (i : ℕ) (u : Memory) : Prop :=
  SameOutside (quotientCells dst xs.length) m u ∧
  DivideCursor u (src+i) (dst+i) (xs.length-i) ∧
  ∀ j (hj : j < xs.length), j < i → u (dst+j) = xs[j]/d

private theorem quotientLoop_path {W : Window} {m : Memory} {src dst : ℕ}
    (xs : List ℤ) (d : ℤ) (cur : DivideCursor m src dst xs.length)
    (one : m 4 = 1) (fac : m 54 = d)
    (data : Stored m src xs) (source : 257 < src) (dest : 257 < dst)
    (hi : src+xs.length ≤ W.hi) (nonclobber : dst+xs.length ≤ src)
    (words : ∀ z ∈ xs, bits z ≤ (W.env 0).width) (factor : bits d ≤ (W.env 0).width)
    (out : ∀ z ∈ xs, bits (z/d) ≤ (W.env 0).width) :
    Path W (quotientCells dst xs.length) (.whilePos 62 (block quotientItem)) m
      (9*xs.length+3) (fun u => Stored u dst (xs.map (· / d))) := by
  let D := quotientCells dst xs.length
  have control : ctl ∈ D := by simp [D,quotientCells,control_eq]
  have transfer (i : ℕ) (_ : i ≤ xs.length) (u : Memory) (h : QuotientState m src dst xs d i u) :
      QuotientState m src dst xs d i (u.update ctl 1) := by
    obtain ⟨same,⟨r60,r61,r62⟩,written⟩ := h
    exact ⟨same.update control _,⟨by simpa [control_eq] using r60,by simpa [control_eq] using r61,by simpa [control_eq] using r62⟩,
      fun j hj hji => by simpa [Finsupp.update_apply,show dst+j ≠ ctl by rw [control_eq]; omega] using written j hj hji⟩
  have item (i : ℕ) (lt : i < xs.length) (u : Memory) (state : QuotientState m src dst xs d i u) :
      Path W D (block quotientItem) u 6 (QuotientState m src dst xs d (i+1)) := by
    obtain ⟨same,cur,written⟩ := state
    rw [show xs.length-i = (xs.length-(i+1))+1 by omega] at cur
    have mem : xs[i] ∈ xs := List.getElem_mem ..
    obtain ⟨z,k,run,paid,changed,reg,value⟩ := quotientItem_path cur
      ((same 4 (by simp [D,quotientCells]; omega)).trans one)
      ((same 54 (by simp [D,quotientCells]; omega)).trans fac)
      ((same _ (by simp [D,quotientCells]; omega)).trans (data i lt))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (words _ mem) factor (out _ mem)
    have inside : quotientCells (dst+i) 1 ⊆ D := fun j hj =>
      (Finset.mem_union.mp hj).elim (Finset.mem_union_left _) fun cell => by
        have := Finset.mem_Ico.mp cell; exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    refine ⟨z,k,run,paid,changed.mono inside,same.trans (changed.mono inside),by simpa [Nat.add_assoc] using reg,
      fun j hj hjnext => ?_⟩
    by_cases eq : j = i
    · subst j; exact value
    · exact (changed _ (by simp [quotientCells]; omega)).trans (written j hj (by omega))
  obtain ⟨u,k,loop,paid,frame,atEnd⟩ := Candidate.IntegerPreimage.counted
    (r := 62) (by (rw [control_eq]; omega)) control (show xs.length ≤ W.hi by omega)
    (QuotientState m src dst xs d) (fun _ _ _ h => h.2.1.left) transfer item 0 (Nat.zero_le _) m
    ⟨SameOutside.refl _ _,by simpa using cur,by omega⟩
  exact ⟨u,k,loop,by omega,frame,fun i hi => by
    have lt : i < xs.length := by simpa using hi
    simpa only [List.getElem_map] using atEnd.2.2 i lt lt⟩

theorem quotientLoop {W w : Window} {m : Memory} {src : ℕ}
    (xs : List ℤ) (d : ℤ) (high : w.hi ≤ W.hi)
    (base : m 0 = w.ptr) (one : m 4 = 1) (zero : m 5 = 0) (two : m 6 = 2)
    (count : m 7 = xs.length) (source : m 48 = src) (fac : m 54 = d)
    (slots : w.ptr+2+xs.length ≤ src) (hi : src+xs.length ≤ w.hi)
    (data : Stored m src xs) (words : ∀ z ∈ xs, bits z ≤ (W.env 0).width)
    (factor : bits d ≤ (W.env 0).width) (out : ∀ z ∈ xs, bits (z/d) ≤ (W.env 0).width) :
    ∃ t u k, Steps W (block quotientStart) m t 3 ∧
      Steps W (.whilePos 62 (block quotientItem)) t u k ∧ k ≤ 9*xs.length+3 ∧
      SameOutside (footprint w) m u ∧ Stored u (w.ptr+2) (xs.map (· / d)) ∧
      ∀ i < 60, u i = m i := by
  have above := w.above
  have wr : writesIn (quotientCells (w.ptr+2) xs.length) quotientStart m := by collect_eval [quotientStart,quotientCells]
  let t := evalBlock quotientStart m; have same := evalBlock_frame wr
  obtain ⟨u,k,loop,paid,frame,os⟩ := quotientLoop_path xs d
    (by constructor <;> collect_eval [t,quotientStart,base,zero,two,count,source])
    ((same 4 (by simp [quotientCells]; omega)).trans one) ((same 54 (by simp [quotientCells]; omega)).trans fac)
    (stored_stable data same (by intro i il; simp [quotientCells]; omega)) (by omega) (by omega) (by omega)
    slots words factor out
  have all := same.trans frame
  exact ⟨t,u,k,Steps.block _ (by collect_eval [quotientStart,base,zero,two,count,source]),loop,paid,
    all.mono (fun i h => by simp [quotientCells] at h; simp [footprint]; omega),
    os, fun i il => all i (by simp [quotientCells]; omega)⟩

end LinftySVP.Layered.Enumeration.Impl.Collect
