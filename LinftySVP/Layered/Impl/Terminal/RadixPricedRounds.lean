import LinftySVP.Layered.Impl.Terminal.RadixPricedPass
import LinftySVP.Layered.Impl.Terminal.RadixDrive

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort.Priced
open Algorithm Structured Kit Termination Merge Search.Terminal
open private Machine.sortPass from LinftySVP.Layered.Impl.Terminal.Index

theorem stop_word {w : Window} (p : ℕ) (cap : p.size+3 ≤ (w.env 0).width) :
    bits (((p+1 : ℕ):ℤ)) ≤ (w.env 0).width := by
  have one : bits (1 : ℤ) ≤ p.size+1 := by change 1 ≤ _; omega
  rw [Nat.cast_add,Nat.cast_one]
  exact (Random.bits_add_le _ _ (by (change p.size ≤ p.size+1; omega)) one).trans (by omega)

theorem divisor_word {w : Window} {p : ℕ} (i : ℕ) (idx : i ≤ p.size) (cap : p.size+3 ≤ (w.env 0).width) :
    bits ((2^i : ℕ):ℤ) ≤ (w.env 0).width := by change (2^i).size ≤ _; rw [Nat.size_pow]; omega

theorem guard_word {w : Window} (p i : ℕ) (idx : i ≤ p.size) (cap : p.size+3 ≤ (w.env 0).width) :
    bits (((p+1 : ℕ):ℤ)-((2^i : ℕ):ℤ)) ≤ (w.env 0).width := by
  have pw : bits (p : ℤ) ≤ p.size+1 := by change p.size ≤ p.size+1; omega
  have D : bits ((2^i : ℕ):ℤ) ≤ p.size+2 := by change (2^i).size ≤ _; rw [Nat.size_pow]; omega
  rw [Nat.cast_add,Nat.cast_one]
  exact (Random.bits_sub_le _ _ (Random.bits_add_le _ _ pw (by (change 1 ≤ _; omega))) D).trans cap

theorem rounds {w : Window} (xs : List Radix.Record) (p a b : ℕ) (al : 257 < a) (bl : 257 < b)
    (sep : Separate a b xs.length) (i left x y : ℕ) (m : Memory) (stop : i+left=p.size) (sides : Sides a b x y)
    (bank : Bank x y xs.length p (2^i) m) (guard : m 153=(p+1 : ℕ)-(↑(2^i : ℕ) : ℤ))
    (stored : Pairs m x (Radix.rounds i xs))
    (ar : a+2*xs.length ≤ w.hi) (br : b+2*xs.length ≤ w.hi)
    (words : ∀ x ∈ xs, bits x.key ≤ (w.env 0).width ∧ bits x.id ≤ (w.env 0).width)
    (pw : p.size+3 ≤ (w.env 0).width) :
    ∃ (u : Memory) (k src dst : ℕ), Steps w (.whilePos 153 Machine.sortPass) m u k ∧
      k ≤ (29*xs.length+22)*left+3 ∧ SameOutside (buffers a b xs.length) m u ∧
      Sides a b src dst ∧ u 148=(src : ℤ) ∧ u 149=(dst : ℤ) ∧ Pairs u src (Radix.rounds p.size xs) := by
  have top : ctl < w.hi := by change 256 < w.hi; omega
  have terminal := stop_word (w := w) p pw
  have high : 257<x ∧ 257<y := by rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by omega,by omega⟩
  have ctrl : ctl ∈ buffers a b xs.length := Finset.mem_union_left _ (by decide)
  induction left generalizing i x y m with
  | zero =>
    have eqn : i=p.size := by omega
    subst i
    have sz := Nat.lt_size_self p
    have neg : ¬0 < m 153 := by rw [guard]; omega
    exact ⟨_,3,x,y,Steps.whileDone (r := (153 : Fin 256)) neg top (by change bits (m 153) ≤ _; rw [guard]; exact guard_word p p.size le_rfl pw),by simp,(SameOutside.refl _ _).update ctrl 1,sides,
      by simpa [Finsupp.update_apply,show ctl=256 by rfl] using bank.source,
      by simpa [Finsupp.update_apply,show ctl=256 by rfl] using bank.target,
      stored.keep (fun j lo _ => by simp [Finsupp.update_apply,show ctl=256 by rfl,show j≠256 by omega])⟩
  | succ left ih =>
    have pos : 0 < m 153 := by
      have le := Nat.lt_size.mp (show i < p.size by omega)
      rw [guard]; omega
    have sep' : Separate x y (Radix.rounds i xs).length := by
      rw [Radix.rounds_length]
      rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact sep | exact sep.symm
    have bank' : Bank x y (Radix.rounds i xs).length p (2^i) m := by rw [Radix.rounds_length]; exact bank
    have caps : x+2*(Radix.rounds i xs).length ≤ w.hi ∧ y+2*(Radix.rounds i xs).length ≤ w.hi := by
      rw [Radix.rounds_length]; rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by omega,by omega⟩
    have div : bits ((2^i : ℕ):ℤ) ≤ (w.env 0).width := divisor_word i (by omega : i ≤ p.size) pw
    have doubled : bits (((2^i)*2 : ℕ):ℤ) ≤ (w.env 0).width := by
      rw [← pow_succ]; exact divisor_word (i+1) (by omega : i+1 ≤ p.size) pw
    have vals (y : Radix.Record) (hy : y ∈ Radix.rounds i xs) := words y ((Radix.rounds_perm i xs).mem_iff.mp hy)
    obtain ⟨v,k,pass,cost,f,bk,next,data⟩ := Priced.pass (Radix.rounds i xs) bank' high.1 high.2 sep' stored caps.1 caps.2 vals div doubled terminal
    rw [Radix.rounds_length] at cost f bk
    obtain ⟨bankNext,guardNext,dataNext,frameNext⟩ := round_next (i := i) sides high.2 f bk next data
    obtain ⟨u,j,s,d,tail,bound,g,sw,sr,ds,final⟩ := ih (i+1) y x (v.update ctl 1) (by omega) sides.swap
      bankNext guardNext dataNext ⟨high.2,high.1⟩
    exact ⟨u,_,s,d,Steps.whileMore (r := (153 : Fin 256)) pos top (by change bits (m 153) ≤ _; rw [guard]; exact guard_word p i (by omega) pw) pass tail,by rw [Nat.mul_succ]; omega,frameNext.trans g,sw,sr,ds,final⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort.Priced
