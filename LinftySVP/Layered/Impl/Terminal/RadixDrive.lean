import LinftySVP.Layered.Impl.Terminal.RadixRound

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort
open Algorithm Structured Kit Termination Search.Terminal
open private Machine.sortPass from LinftySVP.Layered.Impl.Terminal.Index

def buffers (a b n : ℕ) := roundRegs ∪ (Finset.Ico a (a+2*n) ∪ Finset.Ico b (b+2*n))
def Sides (a b x y : ℕ) := (x=a ∧ y=b) ∨ (x=b ∧ y=a)
theorem Sides.swap {a b x y} (h : Sides a b x y) : Sides a b y x := by unfold Sides at *; tauto

private theorem bank_transfer {src dst n p D m} (h : Bank src dst n p D m) :
    Bank src dst n p D (m.update ctl 1) := by
  obtain ⟨a,b,c,d,e,f,g,k⟩ := h
  constructor <;> simp [Finsupp.update_apply,show ctl=256 by rfl, *]

theorem round_next {xs : List Radix.Record} {a b x y i p : ℕ} {m v : Memory}
    (sides : Sides a b x y) (high : 257 < y) (frame : SameOutside (roundWrites y xs.length) m v)
    (bank : Bank y x xs.length p (2^i*2) v) (guard : v 153=(p+1 : ℕ)-(↑(2^i*2 : ℕ) : ℤ))
    (data : Pairs v y (Radix.pass (2^i) (Radix.rounds i xs))) :
    let t := v.update ctl 1
    Bank y x xs.length p (2^(i+1)) t ∧ t 153=(p+1 : ℕ)-(↑(2^(i+1) : ℕ) : ℤ) ∧
      Pairs t y (Radix.rounds (i+1) xs) ∧ SameOutside (buffers a b xs.length) m t := by
  refine ⟨by simpa only [pow_succ] using bank_transfer bank,
    by simpa [Finsupp.update_apply,show ctl=256 by rfl,pow_succ] using guard,?_,?_⟩
  · apply Pairs.keep (m := v) _ (fun j lo _ => by simp [Finsupp.update_apply,show ctl=256 by rfl,show j≠256 by omega])
    simpa only [Radix.rounds,Nat.cast_pow,Nat.cast_ofNat] using data
  · apply (frame.mono ?_).update (Finset.mem_union_left _ (by decide)) 1
    rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Finset.union_subset_union_right Finset.subset_union_right
    · exact Finset.union_subset_union_right Finset.subset_union_left

theorem rounds_loop (xs : List Radix.Record) (p a b : ℕ) (al : 257 < a) (bl : 257 < b)
    (sep : Separate a b xs.length) (i left x y : ℕ) (m : Memory) (stop : i+left=p.size) (sides : Sides a b x y)
    (bank : Bank x y xs.length p (2^i) m) (guard : m 153=(p+1 : ℕ)-(↑(2^i : ℕ) : ℤ))
    (stored : Pairs m x (Radix.rounds i xs)) :
    ∃ (u : Memory) (k src dst : ℕ), RawPath (.whilePos 153 Machine.sortPass) m u k ∧
      k ≤ (29*xs.length+22)*left+3 ∧ SameOutside (buffers a b xs.length) m u ∧
      Sides a b src dst ∧ u 148=(src : ℤ) ∧ u 149=(dst : ℤ) ∧ Pairs u src (Radix.rounds p.size xs) := by
  have high : 257<x ∧ 257<y := by rcases sides with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨by omega,by omega⟩
  have ctrl : ctl ∈ buffers a b xs.length := Finset.mem_union_left _ (by decide)
  induction left generalizing i x y m with
  | zero =>
    have eqn : i=p.size := by omega
    subst i
    have sz := Nat.lt_size_self p
    have neg : ¬0 < m 153 := by rw [guard]; omega
    exact ⟨_,3,x,y,.done (r := (153 : Fin 256)) neg,by simp,(SameOutside.refl _ _).update ctrl 1,sides,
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
    obtain ⟨v,k,pass,cost,f,bk,next,data⟩ := sort_pass (Radix.rounds i xs) bank' high.1 high.2 sep' stored
    rw [Radix.rounds_length] at cost f bk
    obtain ⟨bankNext,guardNext,dataNext,frameNext⟩ := round_next (i := i) sides high.2 f bk next data
    obtain ⟨u,j,s,d,tail,bound,g,sw,sr,ds,final⟩ := ih (i+1) y x (v.update ctl 1) (by omega) sides.swap
      bankNext guardNext dataNext ⟨high.2,high.1⟩
    exact ⟨u,_,s,d,.more (r := (153 : Fin 256)) pos pass tail,by rw [Nat.mul_succ]; omega,frameNext.trans g,sw,sr,ds,final⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Sort
