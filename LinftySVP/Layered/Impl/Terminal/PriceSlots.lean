import LinftySVP.Layered.Impl.Terminal.InitialPage

/-! Store the actual child address, work allowance, report fee and binary
pitch in the parked parent spill, without reading the old cells. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
open Algorithm Structured Kit Model

def stores : Ops := [.add 82 82 83,.mul 82 82 42,.add 7 Machine.spill 82] ++
  Machine.saveSlot Machine.Slot.child 7 ++ Machine.saveSlot Machine.Slot.remaining 44 ++ Machine.saveSlot Machine.Slot.fee 45
def storeParts : List Text := [block stores,Merge.Machine.power 42 14 40,block (Machine.saveSlot Machine.Slot.pitch 42)]
def parkedWrites (s : ℕ) : Finset ℕ := {7,42,82,212,245,ctl,s,s+3,s+8,s+9}

structure PriceCells (a : Input) (s : ℕ) (m : Memory) : Prop where
  child : m s = ((s+page a.n a.S : ℕ) : ℤ)
  balance : m (s+3) = (Wcap a.n a.S : ℤ)
  fee : m (s+8) = (overhead a.n a.S : ℤ)
  pitch : m (s+9) = ((2^a.n : ℕ) : ℤ)

def commits (s : ℕ) : Finset ℕ := {7,82,245,s,s+3,s+8}
private def saveTrace (s off : ℕ) (src : Fin 256) (v : ℕ) : List Merge.Words.Instruction :=
  [.lit 245 off,.add 245 244 245 s off,.store 245 src (s+off) v]

local macro "price_cells" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) (disch := omega) [Merge.Words.valid,Merge.Words.Instruction.legal,
    Merge.Words.Instruction.put,Merge.Words.Instruction.dest,Merge.Words.Instruction.value,
    Merge.Words.replay,Finsupp.update_apply,saveTrace,commits,Nat.add_comm 0, *] <;>
    (repeat' apply And.intro) <;> first | assumption | rfl | omega | skip))

private theorem commit {w : Window} {s l r c fee left : ℕ} {m : Memory}
    (spill : m 244 = s) (a : m 82=l) (b : m 83=r) (cap : m 42=c)
    (balance : m 44=left) (cost : m 45=fee) (positive : 0 < c)
    (high : 257 < s) (ptr : s+(l+r)*c ≤ w.hi) (room : s+9 < w.hi)
    (cc : c ≤ w.hi) (fc : fee ≤ w.hi) (wc : left ≤ w.hi) :
    let u := evalBlock stores m
    Steps w (block stores) m u 12 ∧ SameOutside (commits s) m u ∧
      u s=((s+(l+r)*c : ℕ) : ℤ) ∧ u (s+3)=(left : ℤ) ∧ u (s+8)=(fee : ℤ) := by
  have value := Nat.le_mul_of_pos_right (l+r) positive
  let tr : List Merge.Words.Instruction :=
    [.add 82 82 83 l r,.mul 82 82 42 (l+r) c,.add 7 244 82 s ((l+r)*c)] ++
    saveTrace s 0 7 (s+(l+r)*c) ++ saveTrace s 3 44 left ++ saveTrace s 8 45 fee
  have ok : Merge.Words.valid w (commits s) tr m := by unfold tr; price_cells
  obtain ⟨safe,write,eqn⟩ := Merge.Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w stores m at safe
  change writesIn (commits s) stores m at write
  change evalBlock stores m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame write,?_⟩
  rw [eqn]; unfold tr; price_cells

private theorem pitch {w : Window} {s cnt : ℕ} {m : Memory} (spill : m 244 = s) (val : m 42=cnt)
    (high : 257 < s) (room : s+9 < w.hi) (cap : cnt ≤ w.hi) :
    let u := evalBlock (Machine.saveSlot Machine.Slot.pitch 42) m
    Steps w (block (Machine.saveSlot Machine.Slot.pitch 42)) m u 3 ∧ SameOutside ({245,s+9}:Finset ℕ) m u ∧
      u (s+9)=(cnt : ℤ) := by
  let tr := saveTrace s 9 42 cnt
  have ok : Merge.Words.valid w {245,s+9} tr m := by unfold tr; price_cells
  obtain ⟨safe,write,eqn⟩ := Merge.Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w (Machine.saveSlot Machine.Slot.pitch 42) m at safe
  change writesIn {245,s+9} (Machine.saveSlot Machine.Slot.pitch 42) m at write
  change evalBlock (Machine.saveSlot Machine.Slot.pitch 42) m = _ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame write,?_⟩
  rw [eqn]; unfold tr; price_cells

theorem store_path (a : Input) {w : Window} {m : Memory} {s : ℕ} (dim : m 40=a.n)
    (z : m 12=0) (one : m 13=1) (two : m 14=2) (spill : m 244=s)
    (factor : m 42=(3^a.n : ℕ)) (l : m 82=(pageLeft a.n : ℤ)) (r : m 83=(pageRight a.n a.S : ℤ))
    (left : m 44=(Wcap a.n a.S : ℤ)) (fee : m 45=(overhead a.n a.S : ℤ))
    (high : 257 < s) (room : s+page a.n a.S ≤ w.hi) (slots : s+9 < w.hi) :
    ∃ u, Steps w (Machine.seqs storeParts) m u (5*a.n+20) ∧ SameOutside (parkedWrites s) m u ∧
      PriceCells a s u ∧ u 42=((2^a.n : ℕ) : ℤ) := by
  have hi : page a.n a.S ≤ w.hi := by omega
  have pg : (pageLeft a.n+pageRight a.n a.S)*3^a.n = page a.n a.S := Nat.mul_comm ..
  have fits := page_factors a.n a.S
  have W := (Query.budget_le_page a.n a.S).trans hi
  have F : overhead a.n a.S ≤ Wcap a.n a.S := by
    rw [Merge.Tariff.budget_eq]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have cp : s+(pageLeft a.n+pageRight a.n a.S)*3^a.n ≤ w.hi := pg.symm ▸ room
  obtain ⟨run,f,child,work,price⟩ := commit spill l r factor left fee (by positivity) high cp slots (fits.1.trans hi)
    (F.trans W) W
  rw [pg] at child
  have keep (q : ℕ) (small : q ≤ 256) (clean : q ∉ ({7,82,245}:Finset ℕ)) :=
    f q (by simp [commits] at clean ⊢; omega)
  have exponent : a.n ≤ w.hi := (Nat.lt_two_pow_self (n := a.n)).le.trans (fits.2.trans hi)
  obtain ⟨v,pow,g,res⟩ := Merge.Powers.dynamic (w := w) 42 14 40 2 a.n (by decide) (by decide)
    ((keep 14 (by decide) (by decide)).trans two) ((keep 40 (by decide) (by decide)).trans dim)
    ((keep 12 (by decide) (by decide)).trans z) ((keep 13 (by decide) (by decide)).trans one)
    (by omega) exponent (fun i le => Merge.Rank.address_word w ((Nat.pow_le_pow_right (by decide : 0 < 2) le).trans (fits.2.trans hi)))
    (Merge.Rank.address_word w (show 2 ≤ w.hi by omega))
  obtain ⟨last,h,final⟩ := pitch ((g 244 (by decide)).trans ((keep 244 (by decide) (by decide)).trans spill))
    res high slots (fits.2.trans hi)
  have saved := g.union_trans h
  have off (i : ℕ) (ne : i ≠ s+9) (lo : 256 < i) := saved i (by simp [show ctl=256 by rfl]; omega)
  have run' := run.seq (pow.seq (last.seq (Steps.skip w _)))
  have total : 12+((5*a.n+5)+(3+0)) = 5*a.n+20 := by omega
  rw [total] at run'
  refine ⟨_,run',((f.union_trans g).union_trans h).mono ?_,
    ⟨(off s (by omega) (by omega)).trans child,(off _ (by omega) (by omega)).trans work,
      (off _ (by omega) (by omega)).trans price,final⟩,(h 42 (by simp; omega)).trans res⟩
  intro i ix
  simpa [commits,parkedWrites,show ctl=256 by rfl,or_assoc,or_left_comm,or_comm] using ix

end LinftySVP.Layered.Main.Impl.Terminal.Bootstrap
