import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumSlots
import LinftySVP.Layered.Impl.ReduceBasis.MVKeyAndMarkDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps UniformPreparedScore

theorem keyU {d} (z : Coeff d) (src dst : R) (p : ℕ) (hp : 257<p) :
    Fragment (keyOf src dst) (keyWrites dst) (fun a => a src.val=(p : ℤ) ∧ a rank.val=(d : ℤ) ∧
      Literals a ∧ CoeffAt a p z) (fun v => v dst.val=(C5.parity z : ℤ)) := by
  refine ⟨⟨9*d+10,p+d,addressBits p+addressBits d+d+zwidth z+1⟩,fun w fit a h => ?_⟩
  have vals : ∀ j : Fin d, a (p+j.val)=z j := h.2.2.2.elim (fun h => by omega) And.right
  obtain ⟨v,st,fr,out⟩ := key_run z src dst p hp w fit.1 fit.2 a h.1 h.2.1 h.2.2.1 vals
  exact ⟨v,_,st,le_rfl,fr,out⟩

/-- The two walk/relax operands and the occupied-slot meter have distinct
destinations. All three execute the same counted width scan. -/
inductive MeterSlot | left | right | old
def MeterSlot.reg : MeterSlot → R | .left => 140 | .right => 141 | .old => 193

theorem coeffMeterU {d} (slot : MeterSlot) (src : R) (hs : 67 ≤ src.val) (ne : src.val≠slot.reg.val)
    (p : ℕ) (z : Coeff d) :
    Fragment (coeffWidth src slot.reg) (insert slot.reg.val (locals 67)) (UniformPreparedPick.CIn src p z)
      (fun v => v slot.reg.val=(zwidth z : ℤ)) := by
  let dst := slot.reg
  let P := UniformPreparedPick.CIn src p z
  let D := insert dst.val (locals 67)
  let W := (D.erase 61).erase 62
  have dh : 67≤dst.val := by cases slot <;> decide
  have ctlD : dst.val≠ctl := by have := dst.isLt; change _≠256; omega
  have keep {a b : Memory} (h : P a) {E : Finset ℕ} (sub : E⊆D) (fr : SameOutside E a b) : P b := by
    have f := fr.mono sub
    have loc := f.mono (show D⊆locals 256 by cases slot <;> decide)
    exact ⟨local_literals loc h.1,(f 161 (by cases slot <;> decide)).trans h.2.1,
      (f _ (by have := src.isLt; simp [D,dst,locals,show ctl=256 from rfl]; omega)).trans h.2.2.1,
      h.2.2.2.keep (by decide) loc⟩
  by_cases hz : p=0 ∧ z=0 ∨ 257<p
  swap; · exact vacuous (fun u h => hz (h.2.2.2.imp id And.left))
  let f (i : Fin d) : ℤ := (z i).natAbs.size+1
  let n (k : ℕ) : ℤ := 1+LLL.prefSum f k
  let I (k : ℕ) (a : Memory) := P a ∧ a dst.val=n k
  let plus : Ops := [.add dst dst 65,inc dst]
  let body := seqs [getZ 63 src 61,bitLength 63 65,block plus]
  have row (i : Fin d) : Fragment body W
      (fun a => I i.val a ∧ a 61=(i.val : ℤ) ∧ a 62=((d-i.val : ℕ) : ℤ) ∧ a 45=1) (I (i.val+1)) := by
    let P0 (a : Memory) := I i.val a ∧ a 61=(i.val : ℤ) ∧ a 62=((d-i.val : ℕ) : ℤ) ∧ a 45=1
    apply Path.certify
    intro a h
    obtain ⟨b,rd,ab,x⟩ := Path.run (getZU 63 src 61 P0 p i.val (z i) (fun _ h => h.1.1.2.2.1)
      (fun _ h => h.2.1) (coeff_cases i (fun _ h => h.1.1.2.2.2) hz)) a h
    have hb j := keep (h j).1.1 (by cases slot <;> decide) (ab j)
    obtain ⟨c,bits,bc,len⟩ := Path.run (SlideMemory.uniformPaid (SlideMeasure.bitMeter 63 65 (z i))) b
      (fun j => ⟨(hb j).1,x j⟩)
    let E := insert (63 : ℕ) (locals 50) ∪ SlideMeasure.bitsWrites 65
    have ac j : SameOutside E (a j) (c j) := ((ab j).mono Finset.subset_union_left).trans ((bc j).mono Finset.subset_union_right)
    have hc j := keep (h j).1.1 (by cases slot <;> decide) (ac j)
    have bitsVal j : c j 65=((z i).natAbs.size : ℤ) := len j
    have cv j := (ac j dst.val (by cases slot <;> decide)).trans (h j).1.2
    have add : Path (block plus) c (fun j => evalBlock plus (c j)) := by
      apply Path.block (det := by simp [plus,inc,Named.Op.lower])
      intro l j
      have he : 45≠dst.val := by omega
      simp [plus,inc,one,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
        memoryAddresses,operands,Finsupp.update_apply,cv,bitsVal,he,(hc l).1.2.1,(hc j).1.2.1]
    have endFr j : SameOutside {dst.val} (c j) (evalBlock plus (c j)) :=
      evalBlock_frame (by simp [plus,inc,writesIn,Named.Op.lower,bank,Op.writeAddress])
    have total j : SameOutside W (a j) (evalBlock plus (c j)) :=
      ((ac j).mono (by cases slot <;> decide)).trans ((endFr j).mono (by cases slot <;> decide))
    refine ⟨_,rd.seq (bits.seq (add.seq (Path.skip _))),total,fun j => ⟨keep (h j).1.1 (by cases slot <;> decide) (total j),?_⟩⟩
    simp [plus,inc,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show 45≠dst.val by omega,
      cv j,bitsVal j,(hc j).1.2.1,n,LLL.sum_step,f,add_assoc]
  have loop := UniformSupport.times 61 62 rank body d I W (by decide) (by decide) (by decide) (by decide)
    (by cases slot <;> decide) (by cases slot <;> decide) (by cases slot <;> decide)
    (fun _ _ _ fr h => ⟨keep h.1 (by cases slot <;> decide) fr,(fr _ (by cases slot <;> decide)).trans h.2⟩) row
  have ini : Fragment (op (.const dst 1)) D P (fun u => I 0 u ∧ u rank.val=(d : ℤ) ∧ u 44=0 ∧ u 45=1) := by
    apply SlideCount.retain (SlideSwitch.literal {dst.val} dst 1 (by simp) P) (by cases slot <;> decide)
    intro a b h fr val
    have ctx := keep h (by cases slot <;> decide) fr
    exact ⟨⟨ctx,by simpa [n] using val⟩,ctx.2.1,ctx.1.1,ctx.1.2.1⟩
  have path := ini.seq ((SlideCount.retain loop (by cases slot <;> decide : _⊆D) (fun _ _ _ _ h => h)).seq (SlideSwitch.skip D _))
  exact path.weaken (fun _ => id) (fun _ h => by simpa [n,f,zwidth] using h.2)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
