import LinftySVP.Layered.Impl.Grid.Layout
import LinftySVP.Layered.Impl.ReduceBasis.Traversal

/-! Signed floor quotients are written in place after the inverse
matrix-vector product. Register 191 retains the positive common divisor. -/
namespace LinftySVP.Layered.Main.Impl.Grid.Floor
open Algorithm Structured Model Kit
open ReduceBasis (addressWidth)

def beginOps : Ops := [Machine.move 200 194,Machine.move 201 178]
def ops : Ops := [.load 202 200,.ediv 202 202 191,.store 200 202,.add 200 200 176,.sub 201 201 176]
def regs : Finset ℕ := {200,201,202,ctl}
def writes (p n : ℕ) := regs ∪ Finset.Ico p (p+n)

private theorem regAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
local macro "floor_step" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [safeBlock,safeOp,writesIn,
    evalBlock,Machine.move,Named.Op.lower,regAddr,Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,
    Finsupp.update_apply,Function.update_apply,ite_eq_right,Int.toNat_natCast,show bits (0:ℤ)=0 from rfl, *] <;> omega)

private theorem loop {w : Window} (xs : List ℤ) (D p : ℕ) (m : Memory)
    (lo : 256 < p) (cap : p+xs.length ≤ w.hi) (word : D.size ≤ (w.env 0).width)
    (data : ∀ x ∈ xs, bits x ≤ (w.env 0).width)
    (src : Layout.Read m p xs) (base : m 200=p) (count : m 201=xs.length)
    (one : m 176=1) (divisor : m 191=D) :
    ∃ u, Steps w (.whilePos 201 (block ops)) m u (8*xs.length+3) ∧
      SameOutside (writes p xs.length) m u ∧ Layout.Read u p (xs.map (fun a => a/(D:ℤ))) := by
  have room : 256 < w.hi := by omega
  induction xs generalizing p m with
  | nil =>
    have off : m 201=0 := count
    have quit := Steps.whileDone (r := (201:Fin 256)) (w := w) (body := block ops)
      (by change ¬0 < m 201; omega) room (show bits (m 201) ≤ _ by rw [off]; exact Nat.zero_le _)
    exact ⟨_,by simpa using quit,(SameOutside.refl _ m).update (Finset.mem_union_left _ (by decide : ctl∈regs)) 1,
      fun i hi => by simp at hi⟩
  | cons a xs ih =>
    have cap' : p+(xs.length+1) ≤ w.hi := cap
    obtain ⟨raw,tail⟩ := Layout.Read.cons src
    have cnt : m 201=(xs.length:ℤ)+1 := by simpa using count
    have up : addressBits p ≤ (w.env 0).width := addressWidth (by omega)
    have dw : addressBits D ≤ (w.env 0).width := word
    have aw := data a (by simp)
    have ow : bits (1:ℤ) ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
    have cw : bits ((xs.length:ℤ)+1) ≤ (w.env 0).width := by rw [← Nat.cast_succ]; exact addressWidth (by omega)
    have qw : bits (a/(D:ℤ)) ≤ (w.env 0).width :=
      (Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)).trans aw
    have far (i : ℕ) (h : i ≤ 256) : i ≠ p := by omega
    have sep (i : ℕ) (h : i ≤ 256) : p ≠ i := by omega
    let v := evalBlock ops m
    let t := v.update ctl 1
    let E := insert p regs
    have safe : safeBlock w ops m := by unfold ops; floor_step
    have f : SameOutside E m v := evalBlock_frame (ops := ops) (by unfold E ops regs; floor_step)
    have frame : SameOutside E m t := f.update (Finset.mem_insert_of_mem (by decide : ctl∈regs)) 1
    have state : t 200=(p+1:ℕ) ∧ t 201=xs.length ∧ t p=a/(D:ℤ) := by
      constructor
      · simp (disch := omega) [t,v,ops,evalBlock,Named.Op.lower,regAddr,Op.eval,Finsupp.update_apply,
          show ctl=256 from rfl,one,base,far,sep]
      constructor
      · simp (disch := omega) [t,v,ops,evalBlock,Named.Op.lower,regAddr,Op.eval,Finsupp.update_apply,
          show ctl=256 from rfl,one,base,cnt,far,sep]
      · simp (disch := omega) [t,v,ops,evalBlock,Named.Op.lower,regAddr,Op.eval,Finsupp.update_apply,
          show ctl=256 from rfl,one,base,cnt,raw,divisor,far,sep]
    have tail' : Layout.Read t (p+1) xs := by
      intro i hi; exact (frame _ (by simp [E,regs,show ctl=256 from rfl]; omega)).trans (tail i hi)
    obtain ⟨u,path,rest,out⟩ := ih (p+1) t (by omega) (by omega) (fun z h => data z (by simp [h]))
      tail' state.1 state.2.1 ((frame 176 (by simp [E,regs,show ctl=256 from rfl]; omega)).trans one)
      ((frame 191 (by simp [E,regs,show ctl=256 from rfl]; omega)).trans divisor)
    have on : 0 < m 201 := by omega
    have here : E ⊆ writes p (a::xs).length := by
      intro i hi; rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨le_rfl,by simp⟩)
      · exact Finset.mem_union_left _ hi
    have there : writes (p+1) xs.length ⊆ writes p (a::xs).length :=
      Finset.union_subset_union_right (Finset.Ico_subset_Ico (by omega) (by simp; omega))
    refine ⟨u,?_,(frame.mono here).trans (rest.mono there),?_⟩
    · rw [show 8*(a::xs).length+3=1+ops.length+2+(8*xs.length+3) by
        simp only [List.length_cons,Nat.mul_succ]; change 8*xs.length+8+3=1+5+2+(8*xs.length+3); omega]
      exact Steps.whileMore (r := (201:Fin 256)) on room (cnt ▸ cw) (Steps.block _ safe) path
    · intro i hi
      cases i with
      | zero => exact (rest p (by simp [writes,regs,show ctl=256 from rfl]; omega)).trans state.2.2
      | succ i =>
        have ix : i < (xs.map (fun z => z/(D:ℤ))).length := by simpa using hi
        change u (p+(i+1)) = (xs.map (fun z => z/(D:ℤ)))[i]'ix
        rw [show p+(i+1)=p+1+i by omega]
        exact out i ix

theorem run {w : Window} (xs : List ℤ) (D p : ℕ) (m : Memory)
    (lo : 256 < p) (cap : p+xs.length ≤ w.hi) (dw : D.size ≤ (w.env 0).width)
    (word : ∀ x ∈ xs, bits x ≤ (w.env 0).width) (src : Layout.Read m p xs)
    (base : m 194=p) (count : m 178=xs.length) (one : m 176=1) (zero : m 175=0) (divisor : m 191=D) :
    ∃ u, Steps w Machine.floorDivisions m u (8*xs.length+5) ∧
      SameOutside (writes p xs.length) m u ∧ Layout.Read u p (xs.map (fun a => a/(D:ℤ))) := by
  have pw : addressBits p ≤ (w.env 0).width := addressWidth (by omega)
  have nw : addressBits xs.length ≤ (w.env 0).width := addressWidth (by omega)
  let v := evalBlock beginOps m
  have start : Steps w (block beginOps) m v 2 := Steps.block _ (by unfold beginOps; floor_step)
  have f : SameOutside ({200,201}:Finset ℕ) m v := evalBlock_frame (ops := beginOps) (by unfold beginOps; floor_step)
  have ready : v 200=p ∧ v 201=xs.length := by unfold v beginOps; floor_step
  obtain ⟨u,path,fr,out⟩ := loop xs D p v lo cap dw word
    (fun i hi => (f _ (by simp; omega)).trans (src i hi)) ready.1 ready.2
    ((f 176 (by decide)).trans one) ((f 191 (by decide)).trans divisor)
  refine ⟨u,?_,(f.mono ((by decide : ({200,201}:Finset ℕ) ⊆ regs).trans Finset.subset_union_left)).trans fr,out⟩
  rw [show 8*xs.length+5=2+(8*xs.length+3) by omega]
  exact start.seq path

end LinftySVP.Layered.Main.Impl.Grid.Floor
