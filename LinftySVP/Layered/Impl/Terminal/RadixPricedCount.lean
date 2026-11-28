import LinftySVP.Layered.Impl.Terminal.RadixPricedDigit

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort.Priced
open Algorithm Structured Model Kit Termination Merge Search.Terminal

theorem decrement {w : Window} {m : Memory} {n : ℕ} (count : m 153=((n+1 : ℕ):ℤ)) (one : m 241=1)
    (cap : n+1 ≤ w.hi) (room : 256 < w.hi) :
    Steps w (.atom (.sub 153 153 Machine.one)) m (m.update 153 n) 1 := by
  have qw : bits ((n : ℤ)+1) ≤ (w.env 0).width := by simpa using Rank.address_word w cap
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  simpa [Named.Op.lower,bank,Op.eval,count,one] using Steps.atom (w := w) (m := m) (.sub (153 : Fin 256) 153 Machine.one)
    (by intro r bad; cases bad) (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,count,one,qw,w1]; omega)

theorem count {w : Window} (xs : List Radix.Record) (D : ℤ) (m : Memory) (p acc : ℕ) (low : 257 < p)
    (data : Pairs m p xs) (src : m 152=p) (c : m 154=acc) (div : m 151=D) (one : m 241=1) (two : m 242=2)
    (cnt : m 153=xs.length) (room : p+2*xs.length ≤ w.hi) (size : acc+xs.length ≤ w.hi)
    (digits : ∀ x ∈ xs, bits x.key ≤ (w.env 0).width) (dw : bits D ≤ (w.env 0).width) :
    ∃ u k, Steps w (Machine.counted 153 countBody) m u k ∧ k ≤ 12*xs.length+3 ∧
      SameOutside countWrites m u ∧ u 154=((acc+(Radix.bucket D false xs).length : ℕ):ℤ) := by
  induction xs generalizing m p acc with
  | nil =>
    have reg : ctl < w.hi := by change 256 < w.hi; simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at room; omega
    exact ⟨_,3,Steps.whileDone (r := (153 : Fin 256)) (by change ¬0 < m 153; rw [cnt]; decide) reg
      (by change bits (m 153) ≤ _; rw [cnt]; exact Nat.zero_le _),by simp,(SameOutside.refl _ _).update (by decide) 1,
      by simpa [Radix.bucket,Finsupp.update_apply,show ctl=256 by rfl] using c⟩
  | cons x xs ih =>
    let next := acc+if Radix.digit D x=0 then 1 else 0
    have amount : next+xs.length ≤ w.hi := by dsimp only [next]; simp only [List.length_cons] at size; split <;> omega
    have space := room; simp only [List.length_cons,Nat.mul_succ] at space
    have cap : xs.length+1 ≤ w.hi := by omega
    obtain ⟨v,k,cell,paid,f,ptr,sum⟩ := count_cell (w := w) m p acc x D low src data.1 c div one two (by omega) (by omega)
      (digits x List.mem_cons_self) dw
    have lit := (f 241 (by decide)).trans one
    let t := (v.update 153 xs.length).update ctl 1
    have dec := decrement (w := w) ((f 153 (by decide)).trans cnt) lit cap (by omega)
    have frame : SameOutside countWrites m t := ((f.mono (by decide : countRegs ⊆ countWrites)).update (a := 153) (by decide) _).update
      (a := ctl) (by decide) _
    have tail := data.2.2.keep (u := t) (fun i lo _ => frame i (by simp [countWrites,countRegs,show ctl=256 by rfl]; omega))
    obtain ⟨u,j,rest,bj,g,out⟩ := ih t (p+2) next (by omega) tail (by simpa [t,Finsupp.update_apply,show ctl=256 by rfl] using ptr)
      (by simpa [t,next,Finsupp.update_apply,show ctl=256 by rfl] using sum) ((frame 151 (by decide)).trans div)
      ((frame 241 (by decide)).trans one) ((frame 242 (by decide)).trans two) (by simp [t,Finsupp.update_apply,show ctl=256 by rfl])
      (by omega) amount (fun y h => digits y (List.mem_cons_of_mem x h))
    have flag := Steps.whileMore (r := (153 : Fin 256)) (by change 0 < m 153; rw [cnt]; simp) (by change 256 < w.hi; omega)
      (by change bits (m 153) ≤ _; rw [cnt]; exact Rank.address_word w cap) (cell.seq dec) rest
    refine ⟨u,_,flag,by simp only [List.length_cons,Nat.mul_succ]; omega,frame.trans g,?_⟩
    by_cases z : Radix.digit D x=0 <;> simpa [next,Radix.bucket,List.filter_cons,z,add_assoc,add_comm,add_left_comm] using out

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort.Priced
