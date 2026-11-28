import LinftySVP.Layered.Impl.Merge.KeyRows

/-! Physical counted-loop rule for the four passes of the stable bucket sort.
The invariant is evaluated after the compiler's backward transfer. A frame
from the actual pass entry is supplied to each iteration. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Bucket
open Algorithm Structured Kit
open Machine (Reg)

theorem dec111 {w : Window} {m : Memory} (a : ℕ) (v : m 111 = (a+1 : ℕ))
    (one : m 13 = 1) (room : 256 < w.hi) (bound : a+1 ≤ w.hi) :
    Steps w (.atom (.sub 111 111 13)) m (m.update 111 a) 1 := by
  have ww : bits ((a : ℤ)+1) ≤ (w.env 0).width :=
    by simpa only [Nat.cast_add,Nat.cast_one] using Rank.address_word w bound
  have wo : bits (1 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have run := Steps.atom (w := w) (m := m) (.sub (111 : Reg) 111 13)
    (by simp [Named.Op.lower]) (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,one,v,ww,wo]; omega)
  simpa [Named.Op.lower,bank,Op.eval,one,v] using run

def back (m : Memory) (k : ℕ) := (m.update 111 (k : ℤ)).update ctl 1

theorem back_keep (m : Memory) (k i : ℕ) (a : i ≠ 111) (b : i ≠ 256) : back m k i = m i := by
  simp [back,Finsupp.update_apply,show ctl = 256 from rfl,a,b]

theorem back_count (m : Memory) (k : ℕ) : back m k 111 = k := by
  simp [back,show ctl = 256 from rfl,Finsupp.update_apply]

structure Iteration (w : Window) (body : Text) (d : Finset ℕ) (u : Memory)
    (k cost : ℕ) (post : Memory → Prop) : Prop where
  path : ∃ t j, Steps w body u t j ∧ j ≤ cost ∧ SameOutside d u t ∧
    t 111 = (k+1 : ℕ) ∧ t 13 = 1 ∧ post (back t k)

theorem countdown {w : Window} (body : Text) (d : Finset ℕ) (m : Memory) (N cost : ℕ)
    (I : ℕ → Memory → Prop) (room : 256 < w.hi) (bound : N ≤ w.hi) (dc : 111 ∈ d) (cc : ctl ∈ d)
    (initial : I N m) (count : m 111 = N)
    (step : ∀ k < N, ∀ u, SameOutside d m u → I (k+1) u → u 111 = (k+1 : ℕ) →
      Iteration w body d u k cost (I k))
    (exit : ∀ u, I 0 u → I 0 (u.update ctl 1)) :
    ∃ t j, Steps w (Machine.countdown 111 body) m t j ∧ j ≤ (cost+4)*N+3 ∧
      SameOutside d m t ∧ I 0 t := by
  have go (k : ℕ) : ∀ u, k ≤ N → SameOutside d m u → I k u → u 111 = k →
      ∃ t j, Steps w (Machine.countdown 111 body) u t j ∧ j ≤ (cost+4)*k+3 ∧
        SameOutside d u t ∧ I 0 t := by
    induction k with
    | zero =>
      intro u _ _ atZero zero
      exact ⟨_,3,Steps.whileDone (r := (111 : Reg)) (by change ¬0 < u 111; omega) room
        (by change bits (u 111) ≤ _; rw [zero]; exact Nat.zero_le _),by simp,
        (SameOutside.refl d u).update cc 1,exit u atZero⟩
    | succ k ih =>
      intro u le cum atSucc num
      obtain ⟨v,j,run,jc,frame,vc,one,atNext⟩ := (step k le u cum atSucc num).path
      have framed : SameOutside d u (back v k) := (frame.update dc _).update cc _
      obtain ⟨t,i,rest,ic,fr,out⟩ := ih (back v k) (by omega) (cum.trans framed) atNext (back_count ..)
      have trace := Steps.whileMore (r := (111 : Reg)) (m := u) (by change 0 < u 111; omega)
        room (by change bits (u 111) ≤ _; rw [num]; exact Rank.address_word w (le.trans bound))
        (run.seq (dec111 k vc one room (le.trans bound))) rest
      exact ⟨_,_,trace,by rw [Nat.mul_succ]; omega,framed.trans fr,out⟩
  exact go N m le_rfl (SameOutside.refl d m) initial count

def regs : Finset ℕ := Key.keyWrites ∪ Finset.Icc 110 115
def touched (p k : ℕ) := regs ∪ cellRange p k

theorem heap_fixed {p k i : ℕ} (high : 256 < i) (apart : i < p ∨ p+k ≤ i) :
    i ∉ touched p k := by
  simp only [touched,regs,Key.keyWrites,Key.writes,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_Icc,cellRange,Finset.mem_Ico,not_or,show ctl = 256 from rfl]
  omega

theorem counter_in (p k : ℕ) : 111 ∈ touched p k := Finset.mem_union_left _ (by decide)
theorem control_in (p k : ℕ) : ctl ∈ touched p k := Finset.mem_union_left _ (by decide)
theorem key_subset (p k : ℕ) : Key.keyWrites ⊆ touched p k :=
  Finset.subset_union_left.trans Finset.subset_union_left

theorem reg_in {p k r : ℕ} (a : r ∈ regs) : r ∈ touched p k := Finset.mem_union_left _ a
theorem cell_in {p k i : ℕ} (a : p ≤ i) (b : i < p+k) : i ∈ touched p k :=
  Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨a,b⟩)

theorem keep_reg {p k r : ℕ} {m t : Memory} (same : SameOutside (touched p k) m t)
    (high : 256 < p) (low : r < 256) (apart : r ∉ regs) : t r = m r :=
  same r (by simp only [touched,Finset.mem_union,cellRange,Finset.mem_Ico,not_or]; exact ⟨apart,by omega⟩)

end LinftySVP.Layered.Main.Impl.Merge.Bucket
