import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFixedField
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSweepControl
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortTourNumeric
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Fields
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory ConditionBank RuleReplay

abbrev Base (fp : ℕ) := fun u : Memory => u 3=(fp:ℤ)
abbrev Preserves (fp : ℕ) (t : Text) := FixedPiece t (Base fp) (Base fp)
abbrev FixedRule (t : Text) (D : Finset ℕ) (xs ys : List Slice) := Sweeps.FixedFrag t D (Known xs) (Known ys)

theorem get (fp i : ℕ) (r : R) (hi : 257 < fp) (other : r.val≠3) : Preserves fp (SlideWorkspace.get i r) := by
  apply FixedPiece.block (SlideWorkspace.getOps i r) _ _ (by simp [SlideWorkspace.getOps,Named.Op.lower])
  intro u h
  have nat : ((fp:ℤ)+i).toNat=fp+i := by omega
  simp [fixedOps,FixedAccess,SlideWorkspace.getOps,evalBlock,Named.Op.lower,Op.eval,bank,Base,Finsupp.update_apply,
    h,nat,ConditionBank.high (show 24<fp+i by omega),Ne.symm other]

theorem put (fp i : ℕ) (r : R) (hi : 257 < fp) : Preserves fp (SlideWorkspace.put i r) := by
  apply FixedPiece.block (SlideWorkspace.putOps i r) _ _ (by simp [SlideWorkspace.putOps,Named.Op.lower])
  intro u h
  have nat : ((fp:ℤ)+i).toNat=fp+i := by omega
  simp [fixedOps,FixedAccess,SlideWorkspace.putOps,evalBlock,Named.Op.lower,Op.eval,bank,Base,Finsupp.update_apply,
    h,nat,ConditionBank.high (show 24<fp+i by omega),show 3≠fp+i by omega]

private theorem arithmetic (fp : ℕ) (os : Ops)
    (test : ∀ o∈os, (∀ d, o.lower bank 0≠.fairBit d) ∧ ∀ u : Memory,
      FixedAccess o u ∧ ((o.lower bank 0).eval u false) 3=u 3) : Preserves fp (Layered.block os) := by
  apply FixedPiece.block _ _ _ (fun o h => (test o h).1)
  intro u h
  induction os generalizing u with
  | nil => exact ⟨trivial,h⟩
  | cons o os ih =>
    obtain ⟨fix,keep⟩ := (test o List.mem_cons_self).2 u
    have tail := ih (fun a ha => test a (List.mem_cons_of_mem _ ha)) _ (keep.trans h)
    exact ⟨⟨fix,tail.1⟩,tail.2⟩

syntax "frame_program" : tactic
macro_rules | `(tactic|frame_program) => `(tactic|
  first | exact FixedPiece.skip _
        | apply Fields.get <;> first | assumption | decide
        | apply Fields.put <;> assumption
        | (apply arithmetic; simp [FixedAccess,Named.Op.lower,bank,Op.eval,Finsupp.update_apply])
        | (apply (FixedPiece.congr (a := Layered.block [_]) (by intro pc; rfl)); apply arithmetic;
            simp [FixedAccess,Named.Op.lower,bank,Op.eval,Finsupp.update_apply])
        | (apply FixedPiece.seq <;> frame_program))

replay_short_rule load from SlideMemory.loadField replacing [SlideMemory.Rule => FixedRule] := by
  intro fp s n r hp
  exact ⟨loadField fp s n r hp,fun u h => (readFieldFixed fp s r hp).toSource u ((scalar_holds ..).mp h.1)⟩

replay_short_rule move from SlideMemory.moveField replacing [SlideMemory.Rule => FixedRule] := by
  intro fp out src n hf
  have f : Preserves fp (SlideWorkspace.move out src) := (get fp src 152 hf (by decide)).seq (put fp out 152 hf)
  exact ⟨moveField fp out src n hf,fun u h => f.toSource u ((scalar_holds ..).mp h.1)⟩

replay_short_rule add from SlideMemory.addField replacing [SlideMemory.Rule => FixedRule] := by
  intro fp os a b x y hf
  have f : Preserves fp (SlideWorkspace.addSlot os a b) := by
    unfold SlideWorkspace.addSlot; simp only [seqs,List.foldr_cons,List.foldr_nil]; frame_program
  exact ⟨addField fp os a b x y hf,fun u h => f.toSource u ((scalar_holds ..).mp h.1)⟩

replay_short_rule twice from SlideMemory.twoWords replacing [SlideMemory.Rule => FixedRule] := by
  intro fp os a b x y hf
  have f : Preserves fp (SlideWorkspace.twoWords os a b) := by
    unfold SlideWorkspace.twoWords; simp only [seqs,List.foldr_cons,List.foldr_nil]; frame_program
  exact ⟨SlideMemory.twoWords fp os a b x y hf,fun u h => f.toSource u ((scalar_holds ..).mp h.1)⟩

replay_short_rule save from SlideMemory.saveLow replacing [SlideMemory.Rule => FixedRule] := by
  intro fp base x hf
  have f : Preserves fp (seqs (SlideMemory.saves base)) := by
    unfold SlideMemory.saves SlideCalls.saved
    simp only [List.map_cons,List.map_nil,seqs,List.foldr_cons,List.foldr_nil]
    frame_program
  exact ⟨saveLow fp base x hf,fun u h => f.toSource u ((scalar_holds ..).mp h.1)⟩

replay_short_rule start from SlideMemory.startPaid replacing [
  Paid => FixedPaid,PaidRule => Tours.FixedRule,Paid.widen => Tours.widen]

replay_short_rule advance from SlideMemory.advancePaid replacing [
  Paid => FixedPaid,PaidRule => Tours.FixedRule,SlideInstall.keepPaid => Invoke.keepPaid,Paid.seq => Tours.seq]

replay_short_rule finish from SlideMemory.finishPaid replacing [Paid => FixedPaid] := by
  intros; exact FixedPaid.direct (SlideMemory.finishPaid (by assumption)) (by rfl)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.Fields
