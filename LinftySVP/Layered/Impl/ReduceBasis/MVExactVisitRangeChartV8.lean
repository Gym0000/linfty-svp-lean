import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitRangeTransferV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitRanges
open Algorithm Structured Kit ArrayKernel RegisterBounds

private theorem direct {fp u s d z v} (hp : 257<fp) (h : Holds fp s u) (base : u 3=fp)
    (ok : directOK d=true) (value : ValidMark (fp+96) v z) :
    Holds fp (s.set d v) (u.update d z) ∧ (u.update d z) 3=fp := by
  obtain ⟨lo,ne⟩ := of_decide_eq_true ok
  exact ⟨by simpa [loc,lo] using store_mark hp h d value,by simp [Finsupp.update_apply,Ne.symm ne,base]⟩

theorem effect {pc s fp u tag} (hi : 257<fp) (h : Holds fp s u) (t : Stamp.Holds fp u tag)
    (base : u 3=fp) (o : Instr) (ok : allowed pc s tag o=true) (nj : ∀ r dst, o≠.jmpPos r dst) :
    Holds fp (nextMarks pc s tag o) (o.exec pc u).2 ∧ (o.exec pc u).2 3=fp := by
  cases o with
  | const d z => exact direct hi h base ok (valid_lit ..)
  | add d a b => exact direct hi h base ok (valid_sum (regValid h a) (regValid h b))
  | sub d a b => exact direct hi h base ok (valid_diff (regValid h a) (regValid h b))
  | mul d a b => exact direct hi h base ok (valid_product (regValid h a) (regValid h b))
  | ediv d a b | emod d a b => exact direct hi h base ok (valid_empty ..)
  | randBit _ | halt => contradiction
  | jmpPos r dst => exact False.elim (nj r dst rfl)
  | load d p =>
    have ⟨bounds,slot⟩ := Bool.and_eq_true_iff.mp ok
    apply direct hi h base ((Bool.and_eq_true_iff.mp bounds).1)
    by_cases eq : p=155
    · subst p
      cases tag with
      | any | offset _ => simp [allowed.fieldOKRead,virtualSlot] at slot
      | field n =>
        have addr : u 155=(fp+n : ℕ) := t
        simpa [virtualSlot,show (u 155).toNat=fp+n by omega,loc,show ¬257+n≤256 by omega] using
          h (257+n) (by simpa [allowed.fieldOKRead,virtualSlot] using slot)
    · simpa [eq] using valid_empty (fp+96) (u (u p).toNat)
  | store r a =>
    by_cases eq : r=155
    · subst r
      cases tag with
      | any | offset _ => simp [allowed,fieldOK,virtualSlot] at ok
      | field n =>
        have val : u 155=(fp+n : ℕ) := t
        have write := store_mark hi h (257+n) (regValid h a)
        simp only [nextMarks,resultMark,virtualSlot,ite_true,Option.map_some,loc,
          show ¬257+n≤256 by omega,ite_false,Nat.add_sub_cancel_left] at write ⊢
        simpa [FasterSVP.RAM.Instr.exec,show (u 155).toNat=fp+n by omega,Finsupp.update_apply,show 3≠fp+n by omega,base] using
          And.intro write base
    · have test : (regMark s r).2=true ∨ pc=7875 ∧ (regMark s r).1 .address=true := by
        simpa [allowed,eq,Bool.or_eq_true,Bool.and_eq_true] using ok
      have high : 257≤(u r).toNat := by
        rcases test with strong|⟨_,p⟩
        · have bound := (regValid h r).2 strong; omega
        · have bound : 258≤u r := (regValid h r).1 .address p; omega
      simp only [nextMarks,resultMark,eq,ite_false,FasterSVP.RAM.Instr.exec]
      refine ⟨?_,by simp [Finsupp.update_apply,show 3≠(u r).toNat by omega,base]⟩
      split
      · exact regsOnly_ok h high
      · rename_i early
        have wide := (regValid h r).2 (test.resolve_right (fun e => early e.1))
        exact keep_mark h (fun k _ => by unfold loc; split <;> omega)

structure Row where
  marks : Marks := {}
  tag : Stamp := .any
  deriving DecidableEq, Inhabited, Lean.ToExpr

def Row.join (a b : Row) : Row := ⟨a.marks.meet b.marks,if a.tag=b.tag then a.tag else .any⟩
def Row.supplies (a b : Row) := a.marks.supplies b.marks && (b.tag==.any || a.tag==b.tag)
def Row.TrueAt (a : Row) (fp : ℕ) (u : Memory) := Holds fp a.marks u ∧ a.tag.Holds fp u ∧ u 3=fp

theorem Row.weaken {a b fp u} (h : Row.TrueAt a fp u) (ok : a.supplies b=true) : b.TrueAt fp u := by
  obtain ⟨hm,tag⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨Marks.weaken h.1 hm,?_,h.2.2⟩
  rcases Bool.or_eq_true_iff.mp tag with any|same
  · rw [beq_iff_eq.mp any]; trivial
  · rw [←beq_iff_eq.mp same]; exact h.2.1

abbrev Chart := ℕ → Row
def nextRow (pc : ℕ) (s : Row) (o : Instr) : Row := ⟨nextMarks pc s.marks s.tag o,afterStamp s.tag o⟩
def yesRow (s : Row) (r : ℕ) : Row := ⟨onPos s.marks r,.any⟩
def fallRow (s : Row) : Row := ⟨s.marks,.any⟩

def checkRow (C : Chart) (pc : ℕ) (o : Instr) :=
  let s := C pc
  allowed pc s.marks s.tag o &&
    match o with
    | .jmpPos r dst => (yesRow s r).supplies (C dst) &&
        ((regMark s.marks r).1 .positive || (fallRow s).supplies (C (pc+1)))
    | _ => (nextRow pc s o).supplies (C (pc+1))

theorem checked_step {C pc fp u} (hi : 257<fp) (o : Instr) (ok : checkRow C pc o=true)
    (h : (C pc).TrueAt fp u) : (C (o.exec pc u).1).TrueAt fp (o.exec pc u).2 := by
  obtain ⟨guard,edges⟩ := Bool.and_eq_true_iff.mp ok
  by_cases br : ∃ r d, o=.jmpPos r d
  · obtain ⟨r,d,rfl⟩ := br
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp edges
    change (C (if 0<u r then d else pc+1)).TrueAt fp u
    split
    · rename_i pos
      exact Row.weaken (a := yesRow (C pc) r) ⟨trueBranch h.1 (by simpa [loc,(of_decide_eq_true guard : r≤256)] using pos),trivial,h.2.2⟩ yes
    · rcases Bool.or_eq_true_iff.mp no with pos|fall
      · have ge : 1≤u r := (regValid h.1 r).1 .positive pos; omega
      · exact Row.weaken (a := fallRow (C pc)) ⟨h.1,trivial,h.2.2⟩ fall
  · have nb : ∀ r d, o≠.jmpPos r d := fun r d eq => br ⟨r,d,eq⟩
    have advance : (o.exec pc u).1=pc+1 := by cases o <;> first | rfl | contradiction | (exfalso; exact nb _ _ rfl)
    have cover : (nextRow pc (C pc) o).supplies (C (pc+1))=true := by cases o <;> first | exact edges | (exfalso; exact nb _ _ rfl)
    obtain ⟨post,base⟩ := effect hi h.1 h.2.1 h.2.2 o guard nb
    rw [advance]
    exact Row.weaken (a := nextRow pc (C pc) o) ⟨post,afterStamp_ok h.2.1 h.2.2 o,base⟩ cover

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitRanges
