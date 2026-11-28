import LinftySVP.Layered.Impl.Leaf.Next

/-! The leaf advance preserves the persistent registers and the portion of
the spill outside the actual appended occurrence. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.PreciseNext

open Algorithm Structured Model Kit Next
open private appendText seek read_descriptor layout_keep advance sign signOps advanceOps
  from LinftySVP.Layered.Impl.Leaf.Next

def registers : Finset ℕ := {4,5,9,12,13,14,16,17,18,19,20,256}
def appendWrites (dst n : ℕ) := registers ∪ Finset.Ico dst (dst+n)
def writes (dst : ℕ) (out : Outcome) :=
  match out with
  | .ok (some xs) => appendWrites dst xs.length
  | _ => registers

private theorem append_path {w : Window} {m : Memory} {plen src dst len left : ℕ} {xs : List ℤ}
    (h : Pending w plen src dst xs m) (lenReg : m 9 = len) (leftReg : m 4 = left)
    (statusReg : m 5 = 0) (lenWidth : bits (len : ℤ) ≤ (w.env 0).width) :
    ∃ u, Steps w appendText m u (16+8*xs.length) ∧ SameOutside (appendWrites dst xs.length) m u ∧
      Copy.Stored u dst xs ∧ u 9 = (len+1 : ℕ) ∧ u 4 = left ∧ u 5 = 0 ∧
      ∀ i, 257 < i → i < dst → u i = m i := by
  have lo := w.above
  obtain ⟨seekStep,seekKeep,ptr,one⟩ := seek h.base h.header h.descriptor
  have p := layout_keep seekKeep (by decide) (by decide) h
  have x : w.ptr+plen+4+1 = w.ptr+plen+5 := by omega
  have y : w.ptr+plen+4+2 = w.ptr+plen+6 := by omega
  obtain ⟨descriptor,keep,regs⟩ := read_descriptor ptr one (by have := h.descriptor; omega) (by omega)
    p.source (x ▸ p.dest) (y ▸ p.count) (by have := h.sourceHigh; omega)
    (by have := h.destHigh; omega) (by have := h.sourceHigh; omega)
  have copyInput := layout_keep keep (by decide) (by decide) p
  have srcLow := h.sourceLow
  have dstLow := h.destLow
  obtain ⟨v,copy,cf,data⟩ := Copy.path (by omega) (by omega) h.sourceHigh h.destHigh
    (Or.inr h.separate) regs copyInput.data h.widths
  have reg (i : ℕ) (i0 : i ∉ ({12,13,14} : Finset ℕ))
      (i1 : i ∉ ({12,16,17,18} : Finset ℕ)) (i2 : i ∉ Copy.bankWrites) (i3 : i < dst) :
      v i = m i := (cf i (Copy.reg_outside i2 i3)).trans ((keep i i1).trans (seekKeep i i0))
  have lenVal := (reg 9 (by decide) (by decide) (by decide) (by omega)).trans lenReg
  have leftVal := (reg 4 (by decide) (by decide) (by decide) (by omega)).trans leftReg
  have statusVal := (reg 5 (by decide) (by decide) (by decide) (by omega)).trans statusReg
  have oneVal := (cf 13 (Copy.reg_outside (by decide) (by omega))).trans ((keep 13 (by decide)).trans one)
  have safe : safeOp w v ((Named.Op.add 9 9 13).lower bank 0) := by
    change (∀ i ∈ [9,9,13], i < w.hi) ∧ ∀ z ∈ [v 9,v 13], bits z ≤ _
    have n := h.descriptor
    have ol : bits 1 ≤ (w.env 0).width := address_word (w := w) (show 1 ≤ w.hi by omega)
    have lenBits : addressBits len ≤ (w.env 0).width := lenWidth
    simp [lenVal,oneVal,lenBits,ol]; omega
  have bump : Steps w (.atom (.add 9 9 13)) v (v.update 9 (len+1 : ℕ)) 1 := by
    have eq : v 9 + v 13 = (len+1 : ℕ) := by rw [lenVal,oneVal]; omega
    have step : Steps w (.atom (.add 9 9 13)) v (v.update 9 (v 9+v 13)) 1 :=
      Steps.atom _ (by intro d h; cases h) safe
    rw [eq] at step
    exact step
  have frame : SameOutside (appendWrites dst xs.length) m v := ((seekKeep.mono (by
      apply Finset.Subset.trans (s₂ := registers) (by decide)
      exact Finset.subset_union_left)).trans
    (keep.mono (by
      apply Finset.Subset.trans (s₂ := registers) (by decide)
      exact Finset.subset_union_left))).trans (cf.mono (by
        exact Finset.union_subset_union (by decide : Copy.bankWrites ⊆ registers) Finset.Subset.rfl))
  have own : 9 ∈ appendWrites dst xs.length := Finset.mem_union_left _ (by decide)
  refine ⟨v.update 9 (len+1 : ℕ), ?_,frame.update own _,?_, by simp, by simp [Finsupp.update_apply,leftVal],
    by simp [Finsupp.update_apply,statusVal],?_⟩
  · rw [show 16+8*xs.length = 6+(5+((8*xs.length+4)+1)) by omega]
    exact seekStep.seq (descriptor.seq (copy.seq bump))
  · intro i hi
    have outside : dst+i ≠ 9 := by omega
    simp [Finsupp.update_apply,outside,data i hi]
  · intro i high prior
    have eq := reg i (by simp; omega) (by simp; omega)
      (by simp [Copy.bankWrites]; omega) prior
    simpa [Finsupp.update_apply,show i ≠ 9 by omega] using eq

theorem path {w : Window} {m : Memory} {plen len left src dst : ℕ} (out : Outcome)
    (room : 257 < w.hi) (iterations : 0 < left)
    (leftReg : m 4 = left) (lenReg : m 9 = len) (statusReg : m 5 = status out)
    (leftWidth : bits (left : ℤ) ≤ (w.env 0).width)
    (lenWidth : bits (len : ℤ) ≤ (w.env 0).width)
    (statusWidth : bits (status out) ≤ (w.env 0).width)
    (pending : ∀ xs, out = .ok (some xs) → Pending w plen src dst xs m) :
    ∃ u, Steps w Next.code m u (cost out) ∧ SameOutside (writes dst out) m u ∧
      u 4 = resultRemaining left out ∧ u 9 = resultLen len out ∧ u 5 = resultTag out ∧
      ∀ xs, out = .ok (some xs) →
        Copy.Stored u dst xs ∧ ∀ i, 257 < i → i < dst → u i = m i := by
  have ctlRoom : ctl < w.hi := by change 256 < w.hi; omega
  have general : registers ⊆ writes dst out := by
    cases out with
    | error => exact Finset.Subset.rfl
    | ok o =>
      cases o with
      | none => exact Finset.Subset.rfl
      | some xs =>
        change registers ⊆ registers ∪ Finset.Ico dst (dst+xs.length)
        exact Finset.subset_union_left
  have ctlMem : ctl ∈ writes dst out := general (by decide : ctl ∈ registers)
  obtain ⟨signStep,keep,z⟩ := sign statusReg statusWidth room
  let s := evalBlock signOps m
  have signWidth : bits (s 14) ≤ (w.env 0).width := by
    rw [z]
    change (-(status out)).natAbs.size ≤ _
    change (status out).natAbs.size ≤ (w.env 0).width at statusWidth
    simpa only [Int.natAbs_neg] using statusWidth
  have h4 := (keep 4 (by decide)).trans leftReg
  have h5 := (keep 5 (by decide)).trans statusReg
  have h9 := (keep 9 (by decide)).trans lenReg
  have keep' : SameOutside (writes dst out) m s := keep.mono ((by decide : ({13,14} : Finset ℕ) ⊆ registers).trans general)
  by_cases err : 0 < s 14
  · cases out with
    | ok draw =>
      have bad : 0 < -status (.ok draw) := z ▸ err
      cases draw <;> norm_num [status] at bad
    | error e =>
      have safe : safeOp w s ((Named.Op.const 4 0).lower bank 0) := by
        change (∀ i ∈ [4], i < w.hi) ∧ ∀ t ∈ [0], bits t ≤ _
        have zero : bits 0 ≤ (w.env 0).width := Nat.zero_le _
        simp [show 4 < w.hi by omega, zero]
      have stop : Steps w (.atom (.const 4 0)) s (s.update 4 0) 1 :=
        Steps.atom _ (by intro d h; cases h) safe
      refine ⟨_,signStep.seq (Steps.ifTrue (r := 14) err ctlRoom signWidth stop),
        keep'.update (general (by decide : 4 ∈ registers)) _,by simp [resultRemaining],?_,?_,?_⟩
      · simpa [Finsupp.update_apply,resultLen] using h9
      · simpa [Finsupp.update_apply,resultTag] using h5
      · intro xs he; cases he
  · cases out with
    | error e =>
      exfalso
      apply err
      change 0 < evalBlock signOps m 14
      rw [z]
      change 0 < ((e.ctorIdx : ℤ)+1)
      positivity
    | ok draw =>
      cases draw with
      | none =>
        have pos : 0 < s 5 := by rw [h5]; decide
        have test := Steps.ifTrue (r := 5) (b := appendText) pos ctlRoom (h5 ▸ statusWidth) (Steps.skip w s)
        obtain ⟨step,frame,leftVal,zero⟩ := advance iterations h4 leftWidth room
        have run := signStep.seq (Steps.ifFalse (r := 14) (a := .atom (.const 4 0)) err ctlRoom signWidth (test.seq step))
        have keep := (keep'.trans (frame.mono ((by decide : ({4,5,13} : Finset ℕ) ⊆ registers).trans general))).update ctlMem 1
        refine ⟨_,run,keep,?_,?_,?_,?_⟩
        · simpa [Finsupp.update_apply,show ctl = 256 from rfl,resultRemaining] using leftVal
        · simpa [Finsupp.update_apply,show ctl = 256 from rfl,resultLen] using (frame 9 (by decide)).trans h9
        · simpa [Finsupp.update_apply,show ctl = 256 from rfl,resultTag] using zero
        · intro xs he; cases he
      | some xs =>
        have h0 : s 5 = 0 := h5
        have off : ¬0 < s 5 := by rw [h0]; decide
        have data := layout_keep keep (by decide) (by decide) (pending xs rfl)
        obtain ⟨v,copied,copyFrame,stored,lenVal,leftVal,_,earlier⟩ := append_path data h9 h4 h0 lenWidth
        have test := Steps.ifFalse (r := 5) (a := .skip) off ctlRoom (h5 ▸ statusWidth) copied
        have control_eq : ctl = 256 := rfl
        have sameLeft : (v.update ctl 1) 4 = left := by simpa [Finsupp.update_apply,control_eq] using leftVal
        obtain ⟨step,frame,left',zero⟩ := advance iterations sameLeft leftWidth room
        have run := signStep.seq (Steps.ifFalse (r := 14) (a := .atom (.const 4 0)) err ctlRoom signWidth (test.seq step))
        have all := ((((keep'.trans copyFrame).update ctlMem 1).trans
          (frame.mono ((by decide : ({4,5,13} : Finset ℕ) ⊆ registers).trans general))).update ctlMem 1)
        refine ⟨_,?_,all,?_,?_,?_,?_⟩
        · change Steps w Next.code m _ (27+8*xs.length)
          rw [show 27+8*xs.length = 2+(1+((1+(16+8*xs.length)+2)+3)+2) by omega]
          exact run
        · simpa [Finsupp.update_apply,control_eq,resultRemaining] using left'
        · have saved := frame 9 (by decide)
          simpa [Finsupp.update_apply,control_eq,resultLen] using saved.trans (by
            simpa [Finsupp.update_apply,control_eq] using lenVal)
        · simpa [Finsupp.update_apply,control_eq,resultTag] using zero
        · intro ys hy
          cases hy
          constructor
          · intro i hi
            have high : 257 < dst+i := by have := data.destLow; have := w.above; omega
            have ne : dst+i ≠ ctl := by rw [control_eq]; omega
            have untouched := frame (dst+i) (by simp; omega)
            simp only [Finsupp.update_apply,ite_eq_right ne] at untouched ⊢
            exact untouched.trans (stored i hi)
          · intro i hi before
            have ne : i ≠ ctl := by rw [control_eq]; omega
            have untouched := frame i (by simp; omega)
            simp only [Finsupp.update_apply,ite_eq_right ne] at untouched ⊢
            exact untouched.trans ((earlier i hi before).trans (keep i (by simp; omega)))

end LinftySVP.Layered.Main.Impl.Leaf.PreciseNext
