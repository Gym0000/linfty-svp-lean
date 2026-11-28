import LinftySVP.Layered.Impl.Grid.Layout
import LinftySVP.Layered.Impl.ReduceBasis.Traversal

namespace LinftySVP.Layered.Main.Impl.Grid.Stride
open Algorithm Structured Model Kit
open ReduceBasis (addressWidth)

def ops : Ops := [.load 206 200,.mul 206 206 190,.store 203 206,
  .add 200 200 176,.add 203 203 178,.sub 204 204 176]
def code : Text := .whilePos 204 (block ops)
def regs : Finset ℕ := {200,203,204,206,ctl}
def cells (dst step left : ℕ) := (Finset.range left).image (fun i => dst+i*step)
def writes (dst step left : ℕ) := regs ∪ cells dst step left

theorem cells_succ (dst s l : ℕ) : cells dst s (l+1) = insert dst (cells (dst+s) s l) := by
  ext a
  simp only [cells,Finset.mem_image,Finset.mem_range,Finset.mem_insert]
  constructor
  · rintro ⟨i,hi,rfl⟩
    cases i with
    | zero => exact Or.inl (by simp)
    | succ i => exact Or.inr ⟨i,by omega,by rw [Nat.succ_mul]; omega⟩
  · rintro (rfl | ⟨i,hi,rfl⟩)
    · exact ⟨0,by omega,by simp⟩
    · exact ⟨i+1,by omega,by rw [Nat.succ_mul]; omega⟩

private theorem addr (r : Fin 256) : bank.address 0 r=r.val := Nat.zero_add _
local macro "stride_step" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [safeBlock,safeOp,evalBlock,writesIn,
    Gamma.Charge.smallBlock,Gamma.Charge.arithmeticFits,Named.Op.lower,addr,Op.instruction,Op.writeAddress,Op.eval,
    memoryAddresses,operands,Finsupp.update_apply,ite_eq_right,Int.toNat_natCast,show ctl=256 from rfl,
    *] <;> omega)

theorem run {w : Window} {B : ℕ} (xs : List ℤ) (src dst step : ℕ) (v : ℤ) (m : Memory)
    (above : 256 < src) (sep : src+xs.length ≤ dst) (cap : dst+xs.length*step ≤ w.hi) (pos : 0 < step)
    (small : ∀ z ∈ xs, bits z ≤ B ∧ bits (z*v) ≤ (w.env 0).width)
    (vw : bits v ≤ B) (fit : B ≤ (w.env 0).width) (strideW : step.size ≤ (w.env 0).width)
    (read : Layout.Read m src xs) (p : m 200=src) (q : m 203=dst) (left : m 204=xs.length)
    (one : m 176=1) (stride : m 178=step) (factor : m 190=v) :
    ∃ u, Gamma.Charge.Steps w B code m u (9*xs.length+3) ∧ SameOutside (writes dst step xs.length) m u ∧
      u 200=((src+xs.length:ℕ):ℤ) ∧ ∀ i (hi : i<xs.length), u (dst+i*step)=xs[i]*v := by
  have room : 256 < w.hi := by omega
  induction xs generalizing src dst m with
  | nil =>
    have off : m 204=0 := left
    have quit := Gamma.Charge.Steps.whileDone (w := w) (b := B) (r := 204) (body := block ops)
      (by change ¬0 < m 204; omega) room (show bits (m 204) ≤ _ by rw [off]; exact Nat.zero_le _)
    exact ⟨_,by simpa [code] using quit,(SameOutside.refl _ m).update (Finset.mem_union_left _ (by decide : ctl∈regs)) 1,
      by simpa [Finsupp.update_apply,show ctl=256 from rfl] using p,fun i hi => by simp at hi⟩
  | cons z xs ih =>
    have length : (z::xs).length=xs.length+1 := rfl
    have cap' : dst+xs.length*step+step ≤ w.hi := by rw [length,Nat.succ_mul] at cap; omega
    have sourceEnd : src+xs.length+1 ≤ dst := by omega
    have val := (Layout.Read.cons read).1
    have cnt : m 204=(xs.length:ℤ)+1 := by simpa using left
    have cw : bits ((xs.length:ℤ)+1) ≤ (w.env 0).width := by rw [← Nat.cast_succ]; exact addressWidth (by omega)
    have ow : bits (1:ℤ) ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
    have sw : addressBits src ≤ (w.env 0).width := addressWidth (by omega)
    have dw : addressBits dst ≤ (w.env 0).width := addressWidth (by omega)
    have stw : addressBits step ≤ (w.env 0).width := strideW
    obtain ⟨zw,productW⟩ := small z (by simp)
    have zbig := zw.trans fit
    have vbig := vw.trans fit
    have far (i : ℕ) (h : i ≤ 256) : i ≠ dst := by omega
    have far' (i : ℕ) (h : i ≤ 256) : dst ≠ i := by omega
    let u := evalBlock ops m
    let a := u.update ctl 1
    let E := insert dst regs
    have head : Gamma.Charge.Steps w B (block ops) m u 6 := by
      apply Gamma.Charge.Steps.block <;> unfold ops <;> stride_step
    have frame : SameOutside E m u := evalBlock_frame (ops := ops) (by unfold E regs ops; stride_step)
    have fr : SameOutside E m a := frame.update (Finset.mem_insert_of_mem (by decide : ctl∈regs)) 1
    have next : a 200=(src+1:ℕ) ∧ a 203=(dst+step:ℕ) ∧ a 204=xs.length ∧ a dst=z*v := by
      unfold a u ops
      simp (disch := omega) [evalBlock,Named.Op.lower,addr,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,
        p,q,left,one,stride,factor,val,far,far']
    have tail : Layout.Read a (src+1) xs := by
      intro j hj
      exact (fr _ (by simp [E,regs,show ctl=256 from rfl]; omega)).trans ((Layout.Read.cons read).2 j hj)
    have keep (j : ℕ) (out : j ∉ regs) (low : j ≤ 256) := fr j (by simp [E,out]; omega)
    obtain ⟨t,rest,ff,last,out⟩ := ih (src+1) (dst+step) a (by omega) (by omega) (by omega)
      (fun x hx => small x (by simp [hx])) tail next.1 next.2.1 next.2.2.1
      ((keep 176 (by decide) (by decide)).trans one) ((keep 178 (by decide) (by decide)).trans stride)
      ((keep 190 (by decide) (by decide)).trans factor)
    have w₁ : E ⊆ writes dst step (z::xs).length := by
      intro j hj
      change j ∈ regs ∪ cells dst step (xs.length+1)
      rw [cells_succ]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Finset.mem_union_right _ (Finset.mem_insert_self ..)
      · exact Finset.mem_union_left _ hj
    have w₂ : writes (dst+step) step xs.length ⊆ writes dst step (z::xs).length := by
      change _ ⊆ regs ∪ cells dst step (xs.length+1)
      rw [cells_succ]
      exact Finset.union_subset_union_right (Finset.subset_insert ..)
    have on : 0 < m 204 := by omega
    refine ⟨t,?_,(fr.mono w₁).trans (ff.mono w₂),last.trans (congrArg (fun x : ℕ => (x:ℤ)) (by omega)),?_⟩
    · rw [show 9*(z::xs).length+3 = 1+6+2+(9*xs.length+3) by rw [length,Nat.mul_succ]; omega]
      exact Gamma.Charge.Steps.whileMore (r := (204:Fin 256)) on room (cnt ▸ cw) head rest
    · intro i hi
      cases i with
      | zero =>
        have f : t dst=a dst := ff _ (by
          intro mem
          rcases Finset.mem_union.mp mem with reg | heap
          · simp [regs,show ctl=256 from rfl] at reg; omega
          · obtain ⟨j,_,eq⟩ := Finset.mem_image.mp heap; omega)
        simpa using f.trans next.2.2.2
      | succ i =>
        rw [Nat.succ_mul,show dst+(i*step+step) = dst+step+i*step by omega]
        exact out i (by simpa using hi)

end LinftySVP.Layered.Main.Impl.Grid.Stride
