import LinftySVP.Layered.Impl.Kit

/-! Register comparisons shared by the row maximum and the incumbent update. -/

namespace LinftySVP.Layered.Main.Impl.ExactSmall
open Algorithm Structured Kit

/-- Register 74 holds zero. A true test copies one word; a false test
executes the compiler transfer through the control cell. -/
def copyIf (g d s : Fin 256) : Text := .ifPos g (block [.add d s 74]) .skip

theorem copyIf_run (g d s : Fin 256) {w : Window} {m : Memory}
    (zero : m 74 = 0) (room : 256 < w.hi)
    (gw : bits (m g.val) ≤ (w.env 0).width) (sw : bits (m s.val) ≤ (w.env 0).width) :
    ∃ u k, Steps w (copyIf g d s) m u k ∧ k ≤ 3 ∧
      SameOutside {ctl,d.val} m u ∧ u d.val = if 0 < m g.val then m s.val else m d.val := by
  by_cases pos : 0 < m g.val
  · have safe : safeBlock w [.add d s 74] m := by
      have := d.isLt
      have := s.isLt
      simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,zero,
        show bits 0 = 0 from rfl]
      omega
    have writes : writesIn {ctl,d.val} [.add d s 74] m := by
      simp [writesIn,Named.Op.lower,bank,Op.writeAddress]
    refine ⟨_,_,Steps.ifTrue pos room gw (Steps.block _ safe),by change 2 ≤ 3; decide,evalBlock_frame writes,?_⟩
    simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zero,pos]
  · refine ⟨_,_,Steps.ifFalse pos room gw (Steps.skip w m),by decide,
      (SameOutside.refl _ _).update (Finset.mem_insert_self ..) 1,?_⟩
    have ne : d.val ≠ ctl := Nat.ne_of_lt d.isLt
    simp [Finsupp.update_apply,ne,pos]

namespace MaxAbs

def neg : Ops := [.sub 73 74 65]
def cmp : Ops := [.sub 73 65 72]
def code : Text := .seq (block neg) (.seq (copyIf 73 65 73)
  (.seq (block cmp) (copyIf 73 72 65)))
def writes : Finset ℕ := {ctl,65,72,73}

theorem run {w : Window} {m : Memory} (x : ℤ) (a K : ℕ) (xr : m 65 = x)
    (ar : m 72 = a) (zero : m 74 = 0) (room : 256 < w.hi) (bx : x.natAbs ≤ K)
    (ba : a ≤ K) (kw : K.size ≤ (w.env 0).width) :
    ∃ u k, Steps w code m u k ∧ k ≤ 8 ∧ SameOutside writes m u ∧
      u 72 = (max a x.natAbs : ℕ) := by
  have xw : bits x ≤ (w.env 0).width := (Nat.size_le_size bx).trans kw
  have nw : bits (-x) ≤ (w.env 0).width := by
    change (-x).natAbs.size ≤ _
    simpa using (Nat.size_le_size bx).trans kw
  have safe : safeBlock w neg m := by
    simp [neg,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
      zero,xr,show bits 0 = 0 from rfl]; omega
  let v := evalBlock neg m
  have touch : writesIn writes neg m := by simp [writes,writesIn,neg,Named.Op.lower,bank,Op.writeAddress]
  have first : SameOutside writes m v := evalBlock_frame touch
  have vr : v 73 = -x := by simp [v,neg,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zero,xr]
  have vz : v 74 = 0 := (first 74 (by decide)).trans zero
  have vx : v 65 = x := by simp [v,neg,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,xr]
  have va : v 72 = a := by simp [v,neg,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ar]
  obtain ⟨t,i,absPath,ic,absFrame,absRead⟩ := copyIf_run 73 65 73 vz room (vr ▸ nw) (vr ▸ nw)
  have tx : t 65 = (x.natAbs : ℤ) := by
    change t 65 = if 0 < v 73 then v 73 else v 65 at absRead
    rw [absRead,vr,vx]; split <;> omega
  have ta := (absFrame 72 (by decide)).trans va
  have tz := (absFrame 74 (by decide)).trans vz
  have sizeX : bits (x.natAbs : ℤ) ≤ (w.env 0).width := (Nat.size_le_size bx).trans kw
  have safeCmp : safeBlock w cmp t := by
    have absw : bits |x| ≤ (w.env 0).width := by simpa only [Int.natCast_natAbs] using sizeX
    have wa : addressBits a ≤ (w.env 0).width := (Nat.size_le_size ba).trans kw
    have wx : addressBits x.natAbs ≤ (w.env 0).width := sizeX
    simp [cmp,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,tx,ta]
    omega
  have cmpWrites : writesIn writes cmp t := by simp [cmp,writes,writesIn,Named.Op.lower,bank,Op.writeAddress]
  let v' := evalBlock cmp t
  have cr : v' 73 = (x.natAbs : ℤ)-a := by
    simp [v',cmp,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,tx,ta]
  have cx : v' 65 = (x.natAbs : ℤ) := by simp [v',cmp,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,tx]
  have ca : v' 72 = a := by simp [v',cmp,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ta]
  have cz : v' 74 = 0 := by simp [v',cmp,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,tz]
  have cw : bits (v' 73) ≤ (w.env 0).width := cr ▸ (Nat.size_le_size (by omega)).trans kw
  obtain ⟨u,j,take,jc,keep,result⟩ := copyIf_run 73 72 65 cz room cw (cx ▸ sizeX)
  refine ⟨_,_,(Steps.block _ safe).seq (absPath.seq ((Steps.block _ safeCmp).seq take)),?_,
    first.trans ((absFrame.mono (by decide)).trans ((evalBlock_frame cmpWrites).trans (keep.mono (by decide)))),?_⟩
  · change 1+(i+(1+j)) ≤ 8; omega
  · change u 72 = if 0 < v' 73 then v' 65 else v' 72 at result
    rw [result,cr,cx,ca]; split <;> omega

end MaxAbs
end LinftySVP.Layered.Main.Impl.ExactSmall
