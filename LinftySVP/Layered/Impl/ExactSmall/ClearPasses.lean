import LinftySVP.Layered.Impl.ExactSmall.Resources

/-! Clear the denominators in two real traversals of the rational
matrix. The input range is untouched until all scaled entries are written. -/

namespace LinftySVP.Layered.Main.Impl.ExactSmall.Clear
open Algorithm Structured Kit Model
open ReduceBasis (addressWidth)

def Pairs (m : Memory) (p : ℕ) (xs : List ℚ) := Cells m p (xs.flatMap wordsQ)

theorem peel {m p x xs} (h : Pairs m p (x::xs)) :
    m p = x.num ∧ m (p+1) = x.den ∧ Pairs m (p+2) xs := by
  change Cells m p (x.num :: (x.den : ℤ) :: xs.flatMap wordsQ) at h
  have head : m (p+0) = x.num := h 0 (by simp)
  refine ⟨by simpa only [Nat.add_zero] using head,
    h 1 (by simp),?_⟩
  intro j hj
  have v := h (j+2) (by simpa only [List.length_cons,Nat.add_lt_add_iff_right] using hj)
  simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm 2 j] using v

def denOps : Ops := [.add 87 87 66,.load 89 87,.mul 85 85 89,.add 87 87 66,.sub 88 88 66]
def denominators : Text := .whilePos 88 (block denOps)
def denWrites : Finset ℕ := {ctl,85,87,88,89}

private theorem den_body {w : Window} {m : Memory} {p a d k : ℕ}
    (ptr : m 87 = p) (acc : m 85 = a) (left : m 88 = (k+1 : ℕ)) (one : m 66 = 1)
    (read : m (p+1) = (d : ℤ)) (lo : 257 < p) (room : p+2 ≤ w.hi) (cr : k+1 ≤ w.hi)
    (aw : a.size ≤ (w.env 0).width) (dw : d.size ≤ (w.env 0).width) :
    let u := evalBlock denOps m
    Steps w (block denOps) m u 5 ∧ SameOutside denWrites m u ∧
      u 87 = (p+2 : ℕ) ∧ u 85 = (a*d : ℕ) ∧ u 88 = (k : ℤ) := by
  have wp : addressBits p ≤ (w.env 0).width := addressWidth (by omega)
  have add : (p : ℤ)+1 = (↑(p+1) : ℤ) := by omega
  have wp' : bits ((p : ℤ)+1) ≤ (w.env 0).width := add ▸ addressWidth (by omega)
  have cw : bits ((k : ℤ)+1) ≤ (w.env 0).width := addressWidth cr
  have w1 : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have wa : addressBits a ≤ (w.env 0).width := aw
  have wd : addressBits d ≤ (w.env 0).width := dw
  have safe : safeBlock w denOps m := by
    simp (disch := omega) [denOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      ite_eq_right,memoryAddresses,operands,ptr,acc,left,one,(by omega),read]; omega
  have touch : writesIn denWrites denOps m := by simp [denOps,denWrites,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_⟩
  simp (disch := omega) [denOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ite_eq_right,
    ptr,acc,left,one,(by omega),read]
  ring

theorem denominators_run {w : Window} {m : Memory} (xs : List ℚ) (p a : ℕ)
    (ptr : m 87 = p) (acc : m 85 = a) (left : m 88 = xs.length) (one : m 66 = 1)
    (data : Pairs m p xs) (lo : 257 < p) (hi : p+2*xs.length ≤ w.hi) (apos : 0 < a)
    (bound : (a*common xs).size ≤ (w.env 0).width) :
    ∃ u, Steps w denominators m u (8*xs.length+3) ∧ SameOutside denWrites m u ∧ u 85 = (a*common xs : ℕ) := by
  induction xs generalizing m p a with
  | nil =>
    have off : ¬ 0 < m 88 := by simp [left]
    exact ⟨_,Steps.whileDone (r := (88 : Fin 256)) off (by change 256 < _; omega) (left ▸ Nat.zero_le _),
      (SameOutside.refl _ _).update (by decide) 1,by simpa [show ctl = 256 from rfl,Finsupp.update_apply,common] using acc⟩
  | cons x xs ih =>
    obtain ⟨_,den,tail⟩ := peel data
    have eqn : a*common (x::xs) = a*x.den*common xs := by change a*(x.den*common xs) = _; ring
    have dx := x.den_pos
    have aa : a ≤ a*x.den*common xs :=
      (Nat.le_mul_of_pos_right _ dx).trans (Nat.le_mul_of_pos_right _ (common_pos xs))
    have dd : x.den ≤ a*x.den*common xs :=
      (Nat.le_mul_of_pos_left _ apos).trans (Nat.le_mul_of_pos_right _ (common_pos xs))
    rw [eqn] at bound
    simp only [List.length_cons,Nat.mul_succ] at hi
    obtain ⟨path,f,ptr',av,lv⟩ := den_body ptr acc left one den lo (by omega) (by omega)
      ((Nat.size_le_size aa).trans bound) ((Nat.size_le_size dd).trans bound)
    let v := (evalBlock denOps m).update ctl 1
    have frame : SameOutside denWrites m v := f.update (by decide) 1
    have low (j : ℕ) (hj : j < 256) : v j = evalBlock denOps m j := by
      simp [v,Finsupp.update_apply,show ctl = 256 from rfl,hj.ne]
    obtain ⟨u,rest,keep,value⟩ := ih (p+2) (a*x.den) ((low 87 (by decide)).trans ptr')
      ((low 85 (by decide)).trans av) ((low 88 (by decide)).trans lv) ((frame 66 (by decide)).trans one)
      (fun i hi => (frame _ (by simp [denWrites,show ctl = 256 from rfl]; omega)).trans (tail i hi))
      (by omega) (by omega) (Nat.mul_pos apos dx) bound
    have on : 0 < m 88 := by simp [left]
    have cw : bits (m 88) ≤ (w.env 0).width := left ▸ addressWidth (by simp only [List.length_cons]; omega)
    refine ⟨u,?_,frame.trans keep,by rwa [eqn]⟩
    rw [show 8*(x::xs).length+3 = 1+5+2+(8*xs.length+3) by simp only [List.length_cons]; omega]
    exact Steps.whileMore (r := (88 : Fin 256)) on (by change 256 < _; omega) cw path rest

def entryOps : Ops := [.load 89 87,.add 87 87 66,.load 91 87,.ediv 92 85 91,
  .mul 89 89 92,.store 90 89,.add 90 90 66,.add 87 87 66,.sub 88 88 66]
def entries : Text := .whilePos 88 (block entryOps)
def regs : Finset ℕ := {ctl,87,88,89,90,91,92}
def writes (o n : ℕ) := regs ∪ Finset.Ico o (o+n)

private theorem entry_body {w : Window} {m : Memory} {p o D k : ℕ} (x : ℚ)
    (ptr : m 87 = p) (out : m 90 = o) (den : m 85 = D) (left : m 88 = (k+1 : ℕ)) (one : m 66 = 1)
    (num : m p = x.num) (denom : m (p+1) = x.den) (lo : 257 < p) (apart : p+2 ≤ o)
    (hi : o < w.hi) (cr : k+1 ≤ w.hi) (bw : D.size ≤ (w.env 0).width)
    (xw : bits x.num ≤ (w.env 0).width) (dw : x.den.size ≤ (w.env 0).width)
    (resultWidth : bits (integer D x) ≤ (w.env 0).width) :
    let u := evalBlock entryOps m
    Steps w (block entryOps) m u 9 ∧ SameOutside (writes o 1) m u ∧ u o = integer D x ∧
      u 87 = (p+2 : ℕ) ∧ u 90 = (o+1 : ℕ) ∧ u 88 = (k : ℤ) := by
  have wp : addressBits p ≤ (w.env 0).width := addressWidth (by omega)
  have wo : addressBits o ≤ (w.env 0).width := addressWidth hi.le
  have wa : bits ((p : ℤ)+1) ≤ (w.env 0).width := by rw [← Nat.cast_one (R := ℤ),← Nat.cast_add]; exact addressWidth (by omega)
  have cw : bits ((k : ℤ)+1) ≤ (w.env 0).width := addressWidth cr
  have w1 : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have wd : addressBits D ≤ (w.env 0).width := bw
  have wx : addressBits x.den ≤ (w.env 0).width := dw
  have wq : bits ((D : ℤ)/x.den) ≤ (w.env 0).width := (Nat.size_le_size (Nat.div_le_self D x.den)).trans bw
  have prod : bits (x.num*((D : ℤ)/x.den)) ≤ (w.env 0).width := resultWidth
  have safe : safeBlock w entryOps m := by
    simp (disch := omega) [entryOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      ite_eq_right,memoryAddresses,operands,ptr,out,den,left,one,num,denom,(by omega)]; omega
  have touch : writesIn (writes o 1) entryOps m := by
    simp (disch := omega) [entryOps,writes,regs,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,
      Finsupp.update_apply,ite_eq_right,out,ptr,one]
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_⟩
  simp (disch := omega) [entryOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ite_eq_right,
    ptr,out,den,left,one,num,denom,(by omega),integer,Int.natCast_ediv]
  ring

theorem entries_run {w : Window} {m : Memory} (xs : List ℚ) (p o D : ℕ)
    (ptr : m 87 = p) (dest : m 90 = o) (den : m 85 = D) (left : m 88 = xs.length) (one : m 66 = 1)
    (data : Pairs m p xs) (lo : 257 < p) (apart : p+2*xs.length ≤ o) (hi : o+xs.length ≤ w.hi)
    (bw : D.size ≤ (w.env 0).width) (bounds : ∀ x ∈ xs, bits x.num ≤ (w.env 0).width ∧
      x.den.size ≤ (w.env 0).width ∧ bits (integer D x) ≤ (w.env 0).width) :
    ∃ u, Steps w entries m u (12*xs.length+3) ∧ SameOutside (writes o xs.length) m u ∧
      Cells u o (xs.map (integer D)) := by
  induction xs generalizing m p o with
  | nil =>
    have off : ¬0 < m 88 := by simp [left]
    exact ⟨_,Steps.whileDone (r := (88 : Fin 256)) off (by change 256 < _; omega) (left ▸ Nat.zero_le _),
      (SameOutside.refl _ _).update (Finset.mem_union_left _ (by decide : ctl ∈ regs)) 1,
      fun j hj => by simp at hj⟩
  | cons x xs ih =>
    obtain ⟨num,denom,tail⟩ := peel data
    simp only [List.length_cons,Nat.mul_succ] at hi apart
    obtain ⟨xw,dw,pw⟩ := bounds x (by simp)
    obtain ⟨path,frame,value,pr,ow,lr⟩ := entry_body x ptr dest den left one num denom lo (by omega) (by omega)
      (by omega) bw xw dw pw
    let v := (evalBlock entryOps m).update ctl 1
    have keep : SameOutside (writes o 1) m v := frame.update (Finset.mem_union_left _ (by decide : ctl ∈ regs)) 1
    have low (j : ℕ) (hj : j < 256) : v j = evalBlock entryOps m j := by
      simp [v,Finsupp.update_apply,show ctl = 256 from rfl,hj.ne]
    have read (j : ℕ) (hj : 256 < j) (lt : j < o) : v j = m j :=
      keep j (by simp [writes,regs,show ctl = 256 from rfl]; omega)
    have plen : (xs.flatMap wordsQ).length = 2*xs.length := by
      simp [List.length_flatMap,List.map_const',wordsQ,Nat.mul_comm]
    obtain ⟨u,rest,last,rdata⟩ := ih (p+2) (o+1) ((low 87 (by decide)).trans pr)
      ((low 90 (by decide)).trans ow) ((keep 85 (by simp [writes,regs,show ctl = 256 from rfl]; omega)).trans den)
      ((low 88 (by decide)).trans lr) ((keep 66 (by simp [writes,regs,show ctl = 256 from rfl]; omega)).trans one)
      (fun j hj => (read _ (by omega) (by omega)).trans (tail j hj)) (by omega) (by omega) (by omega)
      (fun y hy => bounds y (by simp [hy]))
    have on : 0 < m 88 := by simp [left]
    have cw : bits (m 88) ≤ (w.env 0).width := left ▸ addressWidth (by simp only [List.length_cons]; omega)
    refine ⟨u,?_,?_,?_⟩
    · rw [show 12*(x::xs).length+3 = 1+9+2+(12*xs.length+3) by simp only [List.length_cons]; omega]
      exact Steps.whileMore (r := (88 : Fin 256)) on (by change 256 < _; omega) cw path rest
    · apply (keep.mono ?_).trans (last.mono ?_) <;> intro j hj
      all_goals simp only [writes,Finset.mem_union,Finset.mem_Ico,List.length_cons] at hj ⊢
      all_goals rcases hj with h|h
      all_goals first | exact Or.inl h | exact Or.inr (by omega)
    · intro j hj
      cases j with
      | zero =>
        have stable := last o (by simp [writes,regs,show ctl = 256 from rfl]; omega)
        simpa [stable,v,Finsupp.update_apply,show ctl = 256 from rfl,show o ≠ 256 by omega] using value
      | succ j =>
        have mem := rdata j (by simpa using hj)
        simpa [List.getElem_map,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using mem

end LinftySVP.Layered.Main.Impl.ExactSmall.Clear
