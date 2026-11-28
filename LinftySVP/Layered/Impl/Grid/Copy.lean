import LinftySVP.Layered.Impl.Grid.Layout
import LinftySVP.Layered.Impl.ReduceBasis.Traversal

/-! Forward transfer of the root's Gamma and scale words. The source may
overlap the destination on its right. No heap buffer is needed. -/
namespace LinftySVP.Layered.Main.Impl.Grid.Copy
open Algorithm Structured Model Kit
open ReduceBasis (addressWidth)

def ops : Ops := [.load 202 200,.store 205 202,.add 200 200 176,.add 205 205 176,.sub 201 201 176]
def code : Text := .whilePos 201 (block ops)
def regs : Finset ℕ := {200,201,202,205,ctl}
def writes (p n : ℕ) := regs ∪ Finset.Ico p (p+n)

private theorem address (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
local macro "copy_step" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [safeBlock,safeOp,evalBlock,writesIn,
    Named.Op.lower,address,Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,
    Finsupp.update_apply,ite_eq_right,Int.toNat_natCast,show ctl=256 from rfl, *] <;> omega)

theorem run {w : Window} (xs : List ℤ) (p q : ℕ) (m : Memory) (lo : 256 < q)
    (le : q ≤ p) (cap : p+xs.length ≤ w.hi) (read : Layout.Read m p xs)
    (wid : ∀ z ∈ xs, bits z ≤ (w.env 0).width)
    (src : m 200=p) (dst : m 205=q) (left : m 201=xs.length) (one : m 176=1) :
    ∃ u, Steps w code m u (8*xs.length+3) ∧ SameOutside (writes q xs.length) m u ∧
      Layout.Read u q xs ∧ u 205=((q+xs.length:ℕ):ℤ) := by
  have room : ctl < w.hi := by change 256 < w.hi; omega
  induction xs generalizing p q m with
  | nil =>
    have off : m 201=0 := left
    have quit := Steps.whileDone (r := (201:Fin 256)) (w := w) (body := block ops)
      (by change ¬0 < m 201; omega) room (show bits (m 201) ≤ _ by rw [off]; exact Nat.zero_le _)
    exact ⟨_,by simpa [code] using quit,(SameOutside.refl _ m).update (Finset.mem_union_left _ (by decide : ctl ∈ regs)) 1,
      fun i hi => by simp at hi,by simpa [Finsupp.update_apply,show ctl=256 from rfl] using dst⟩
  | cons z xs ih =>
    have cap' : p+(xs.length+1) ≤ w.hi := cap
    obtain ⟨val,more⟩ := Layout.Read.cons read
    have cnt : m 201=(xs.length:ℤ)+1 := by simpa using left
    have wp : addressBits p ≤ (w.env 0).width := addressWidth (by omega)
    have wq : addressBits q ≤ (w.env 0).width := addressWidth (by omega)
    have wz := wid z (by simp)
    have wc : bits ((xs.length:ℤ)+1) ≤ (w.env 0).width := by rw [← Nat.cast_succ]; exact addressWidth (by omega)
    have wo : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
    have sep (i : ℕ) (h : i ≤ 256) : i ≠ q := by omega
    have sep' (i : ℕ) (h : i ≤ 256) : q ≠ i := by omega
    let v := evalBlock ops m
    have safe : safeBlock w ops m := by unfold ops; copy_step
    let D := insert q regs
    have written : SameOutside D m v := evalBlock_frame (ops := ops) (by unfold D ops regs; copy_step)
    let t := v.update ctl 1
    have frame : SameOutside D m t := written.update (Finset.mem_insert_of_mem (by decide : ctl∈regs)) 1
    have state : t 200 = (p+1:ℕ) ∧ t 205 = (q+1:ℕ) ∧ t 201=xs.length ∧ t q=z := by
      unfold t v ops; push_cast; copy_step
    have tail : Layout.Read t (p+1) xs := by
      intro i hi
      exact (frame _ (by simp [D,regs,show ctl=256 from rfl]; omega)).trans (more i hi)
    obtain ⟨u,path,fr,out,endp⟩ := ih (p+1) (q+1) t (by omega) (by omega) (by omega) tail
      (fun x hx => wid x (by simp [hx])) state.1 state.2.1 state.2.2.1
      ((frame 176 (by simp [D,regs,show ctl=256 from rfl]; omega)).trans one)
    have on : 0 < m 201 := by omega
    have f₁ : D ⊆ writes q (z::xs).length := by
      intro a h
      rcases Finset.mem_insert.mp h with rfl | hr
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨le_rfl,by simp⟩)
      · exact Finset.mem_union_left _ hr
    have f₂ : writes (q+1) xs.length ⊆ writes q (z::xs).length :=
      Finset.union_subset_union_right (Finset.Ico_subset_Ico (by omega) (by simp; omega))
    refine ⟨u,?_,(frame.mono f₁).trans (fr.mono f₂),?_,?_⟩
    · rw [show 8*(z::xs).length+3=1+ops.length+2+(8*xs.length+3) by
        simp only [List.length_cons,Nat.mul_succ]
        change 8*xs.length+8+3=1+5+2+(8*xs.length+3)
        omega]
      exact Steps.whileMore (r := (201:Fin 256)) on room (cnt ▸ wc) (Steps.block _ safe) path
    · intro i hi
      cases i with
      | zero => exact (fr q (by simp [writes,regs,show ctl=256 from rfl]; omega)).trans state.2.2.2
      | succ i => simpa [Nat.add_assoc,Nat.add_comm 1 i] using out i (by simpa using hi)
    · exact endp.trans (congrArg (fun a : ℕ => (a:ℤ)) (by simp; omega))

end LinftySVP.Layered.Main.Impl.Grid.Copy
