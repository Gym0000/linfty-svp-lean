import LinftySVP.Layered.Impl.Terminal.RadixPricedMove
import LinftySVP.Layered.Impl.Terminal.RadixPricedCount

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort.Priced
open Algorithm Structured Kit Termination Merge Search.Terminal

private theorem scatter_run {w : Window} (xs : List Radix.Record) (D : ℤ) (m : Memory) (p z o : ℕ) (low : 257 < p) (zl : 257 < z)
    (splitAt : bucketEnd z D false xs ≤ o)
    (separate : p+2*xs.length ≤ z ∨ bucketEnd o D true xs ≤ p)
    (data : Pairs m p xs) (src : m 152=p) (zeroPtr : m 157=z) (onePtr : m 158=o)
    (div : m 151=D) (one : m 241=1) (two : m 242=2) (cnt : m 153=xs.length)
    (room : p+2*xs.length ≤ w.hi) (cap : bucketEnd o D true xs ≤ w.hi)
    (words : ∀ x ∈ xs, bits x.key ≤ (w.env 0).width ∧ bits x.id ≤ (w.env 0).width) (dw : bits D ≤ (w.env 0).width) :
    ∃ u k, Steps w (Machine.counted 153 scatterBody) m u k ∧ k ≤ 17*xs.length+3 := by
  induction xs generalizing m p z o with
  | nil =>
    have reg : ctl < w.hi := by change 256 < w.hi; simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at room; omega
    exact ⟨_,3,Steps.whileDone (r := (153 : Fin 256)) (by change ¬0 < m 153; rw [cnt]; decide) reg
      (by change bits (m 153) ≤ _; rw [cnt]; exact Nat.zero_le _),by simp⟩
  | cons x xs ih =>
    let z' := nextZero D x z
    let o' := nextOne D x o
    let d := target D x z o
    obtain ⟨zle,ole,endZero,endOne,targetLow,targetEnd,spaceZero⟩ := scatter_cursor D z o x xs splitAt
    have highOne : 257 < o := zl.trans_le ((Nat.le_add_right ..).trans splitAt)
    obtain ⟨v,k,cell,b,f,key,id,newSrc,newZ,newO⟩ := scatter_cell (w := w) x src zeroPtr onePtr div one two data.1 data.2.1 low zl highOne (by simp only [List.length_cons,Nat.mul_succ] at room; omega)
      (targetEnd.trans cap) (words x List.mem_cons_self).1 (words x List.mem_cons_self).2 dw
    change SameOutside (scatterRegs ∪ {d,d+1}) m v at f
    have reg (i : ℕ) (hi : i ≤ 256) (ne : i ∉ scatterRegs) := f i (by simp [ne]; omega)
    have count := (reg 153 (by decide) (by decide)).trans cnt
    have literal := (reg 241 (by decide) (by decide)).trans one
    let t := (v.update 153 xs.length).update ctl 1
    have rem := room; simp only [List.length_cons,Nat.mul_succ] at rem
    have small : xs.length+1 ≤ w.hi := by omega
    have dec := decrement (w := w) count literal small (by omega)
    obtain ⟨first,tail⟩ := scatter_advance f data.2.2 low (by
      simp only [List.length_cons] at separate
      omega)
    have unchanged (i : ℕ) (ne : i≠153) (nc : i≠ctl) : t i=v i := by simp [t,Finsupp.update_apply,ne,nc]
    have reg' (i : ℕ) (small : i ≤ 256) (clean : i ∉ scatterBank) : t i=m i :=
      first i (by simp [clean]; omega)
    obtain ⟨u,j,run,bound⟩ := ih t (p+2) z' o' (by omega) (by omega)
      ((endZero.le.trans splitAt).trans ole) (by simp only [List.length_cons] at separate; rw [endOne]; omega)
      tail ((unchanged 152 (by decide) (by decide)).trans newSrc) ((unchanged 157 (by decide) (by decide)).trans newZ)
      ((unchanged 158 (by decide) (by decide)).trans newO) ((reg' 151 (by decide) (by decide)).trans div)
      ((reg' 241 (by decide) (by decide)).trans one) ((reg' 242 (by decide) (by decide)).trans two)
      (by simp [t,Finsupp.update_apply,show ctl=256 by rfl])
      (by omega) (by rw [endOne]; exact cap) (fun y hy => words y (List.mem_cons_of_mem x hy))
    have body := Steps.whileMore (r := (153 : Fin 256)) (by change 0 < m 153; rw [cnt]; simp) (by change 256 < w.hi; omega)
      (by change bits (m 153) ≤ _; rw [cnt]; exact Rank.address_word w small) (cell.seq dec) run
    exact ⟨u,_,body,by simp only [List.length_cons,Nat.mul_succ]; omega⟩

theorem scatter {w : Window} (xs : List Radix.Record) (D : ℤ) (m : Memory) (p z o : ℕ) (low : 257 < p) (zl : 257 < z)
    (splitAt : bucketEnd z D false xs ≤ o)
    (separate : p+2*xs.length ≤ z ∨ bucketEnd o D true xs ≤ p)
    (data : Pairs m p xs) (src : m 152=p) (zeroPtr : m 157=z) (onePtr : m 158=o)
    (div : m 151=D) (one : m 241=1) (two : m 242=2) (cnt : m 153=xs.length)
    (room : p+2*xs.length ≤ w.hi) (cap : bucketEnd o D true xs ≤ w.hi)
    (words : ∀ x ∈ xs, bits x.key ≤ (w.env 0).width ∧ bits x.id ≤ (w.env 0).width) (dw : bits D ≤ (w.env 0).width) :
    ∃ u k, Steps w (Machine.counted 153 scatterBody) m u k ∧ k ≤ 17*xs.length+3 ∧
      SameOutside (scatterWrites D z o xs) m u ∧ Pairs u z (Radix.bucket D false xs) ∧ Pairs u o (Radix.bucket D true xs) := by
  obtain ⟨u,k,run,b⟩ := scatter_run xs D m p z o low zl splitAt separate data src zeroPtr onePtr div one two cnt room cap words dw
  obtain ⟨v,j,raw,_,out⟩ := scatter_loop xs D m p z o low zl splitAt separate data src zeroPtr onePtr div one two cnt
  obtain ⟨_,checked⟩ := raw.realize
  obtain rfl := ReduceBasis.ArrayKernel.uniqueMemory run checked
  exact ⟨u,k,run,b,out⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort.Priced
