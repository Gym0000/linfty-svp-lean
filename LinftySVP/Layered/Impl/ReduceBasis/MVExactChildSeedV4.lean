import LinftySVP.Layered.Impl.ReduceBasis.MVExactChildLayoutV4
import LinftySVP.Layered.Impl.ReduceBasis.SlideAskOracle

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ArrayAudit (facts)
open ConditionBank (code virtual)
open private SlideAsk.putWords SlideAsk.basisWord from LinftySVP.Layered.Impl.ReduceBasis.SlideAskOracle

def childArgumentFields {m d} (D : Mat m d) (c : ℕ) :=
  let a := Mapped.shortArgs D
  [field c 0 m,field c 1 d,field c 2 (SlidePort.basisBase c),
    field c 3 (SlidePort.changeBase c m d),field c 4 (SlidePort.coeffBase c m d),field c 5 (half d),
    field c 6 0,field c 7 0,field c 8 0,field c 9 0,
    field c 10 (SlidePort.outputBase c m d),field c 11 (SlidePort.scratchBase c a .shortVia),
    field c 14 (SlidePort.descBase c m d),field c 15 (SlidePort.dataBase c a .shortVia),field c 16 0]

theorem child_seed_of_fields {m d} (D : Mat m d) (c : ℕ) (hc : 257<c) {u : Memory}
    (h : SlideMemory.Known (reg 14 c::childArgumentFields D c) u)
    (data : SlideInstall.Data (SlideWire.word D) (SlidePort.basisBase c) u) :
    Represents (facts (SlidePort.seed c (Mapped.shortArgs D) .shortVia)) (virtual u) := by
  have high (i : ℕ) (hi : 24 < i) : virtual u i=u i :=
    ((ConditionBank.virtual_aligned u).high_word hi).symm
  have frame := h.2
  simp only [childArgumentFields,known_cons,known_nil,and_true,field,scalar_holds,Nat.add_zero] at frame
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r14,r15,r16⟩ := frame
  refine SlideAsk.putWords ?_ _ (basisData D) ?_
  · refine SlideAsk.putWords ?_ _ [SlidePort.descBase c m d,SlidePort.dataBase c (Mapped.shortArgs D) .shortVia,0] ?_
    · refine SlideAsk.putWords ?_ c (SlidePort.header c (Mapped.shortArgs D) .shortVia) ?_
      · refine SlideAsk.putWords ?_ 3 [c] ?_
        · intro i z hit; simp [facts] at hit
        · intro i; fin_cases i; exact (((ConditionBank.virtual_aligned u) 3).symm.trans ((scalar_holds 14 _ u).mp h.1))
      · intro i
        rw [high _ (by omega)]
        change Fin 12 at i
        fin_cases i <;> first | assumption | simpa using r0
    · intro i
      rw [high _ (by omega)]
      fin_cases i <;> simp only [Fin.zero_eta,Fin.val_zero,Nat.add_zero,Nat.reduceAdd,List.getElem_cons_zero,
        List.getElem_cons_succ] <;> first | assumption | simpa [Nat.add_assoc] using r15 | simpa [Nat.add_assoc] using r16
  · intro i
    have len : (basisData D).length=2*(m*d) := by rw [Plane.basis_length]; ring
    let j : Fin (2*(m*d)) := ⟨i.val,len ▸ i.isLt⟩
    have val : (basisData D)[i.val]=SlideWire.word D j :=
      Option.some.inj ((List.getElem?_eq_getElem i.isLt).symm.trans (SlideAsk.basisWord D j))
    rw [high _ (by dsimp [SlidePort.basisBase,SlideCalls.frameWords]; omega)]
    exact (data j).trans val.symm

def childFieldParts : List Text := [(0,0),(1,55),(2,61),(3,62),(4,63),(5,5),(6,40),(7,40),
  (8,40),(9,40),(10,64),(11,67),(14,65),(15,66),(16,40)].map fun (dst,src) => ConditionProgram.fieldTo dst src

def childHeaderNeeds {m d} (D : Mat m d) (fp c : ℕ) :=
  [reg 14 fp,reg 151 c,field fp 0 m,field fp 55 d,field fp 5 (half d),field fp 40 0]++childLayoutFields D fp c

def childHeaderWrites (c : ℕ) := ({152,155} : Finset ℕ) ∪ Finset.Ico c (c+17)
local macro "child_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp <;> omega))
local macro "child_sub" : tactic => `(tactic|
  (intro i h; simp [childHeaderWrites] at h ⊢; omega))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advance $t; (· unfold childHeaderNeeds childLayoutFields; child_reads); (· child_sub)))
theorem child_fields_uniform {m d} (D : Mat m d) (fp c : ℕ) (hf : 257<fp) (above : fp+96 ≤ c) :
    PaidRule (code (seqs childFieldParts)) (childHeaderWrites c) (childHeaderNeeds D fp c)
      (childArgumentFields D c) 90 := by
  apply SlideStraightCost.paid (ok := by rfl)
  change Rule (seqs (childFieldParts.map code)) _ _ _
  apply beginRule
  adv (field_to_heap fp c 0 0 m hf)
  adv (field_to_heap fp c 1 55 d hf)
  adv (field_to_heap fp c 2 61 (SlidePort.basisBase c) hf)
  adv (field_to_heap fp c 3 62 (SlidePort.changeBase c m d) hf)
  adv (field_to_heap fp c 4 63 (SlidePort.coeffBase c m d) hf)
  adv (field_to_heap fp c 5 5 (half d) hf)
  adv (field_to_heap fp c 6 40 0 hf)
  adv (field_to_heap fp c 7 40 0 hf)
  adv (field_to_heap fp c 8 40 0 hf)
  adv (field_to_heap fp c 9 40 0 hf)
  adv (field_to_heap fp c 10 64 (SlidePort.outputBase c m d) hf)
  adv (field_to_heap fp c 11 67 (SlidePort.scratchBase c (Mapped.shortArgs D) .shortVia) hf)
  adv (field_to_heap fp c 14 65 (SlidePort.descBase c m d) hf)
  adv (field_to_heap fp c 15 66 (SlidePort.dataBase c (Mapped.shortArgs D) .shortVia) hf)
  adv (field_to_heap fp c 16 40 0 hf)
  exact finishRule (by unfold childArgumentFields; child_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
