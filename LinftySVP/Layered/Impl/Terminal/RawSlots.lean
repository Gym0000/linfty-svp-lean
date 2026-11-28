import LinftySVP.Layered.Impl.Terminal.RawBank
import LinftySVP.Layered.Impl.Merge.Signed

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Kit

abbrev Load := Fin 256 × ℕ
def loadReg (e : Load) := e.1.val
def loads (xs : List Load) := xs.flatMap fun e => Machine.loadSlot e.1 e.2
def loadWrites (xs : List Load) := insert 245 (xs.map loadReg).toFinset

theorem loaded {s : ℕ} (xs : List Load) (m : Memory) (sp : m 244=s) (lo : 257 < s)
    (valid : ∀ e ∈ xs, e.1.val ≠ 244 ∧ e.1.val ≠ 245) (distinct : (xs.map loadReg).Nodup) :
    let u := evalBlock (loads xs) m
    SameOutside (loadWrites xs) m u ∧ ∀ e ∈ xs, u e.1.val=m (s+e.2) := by
  induction xs generalizing m with
  | nil => exact ⟨SameOutside.refl _ m,by simp⟩
  | cons e xs ih =>
    have rule := valid e List.mem_cons_self
    have nd := List.nodup_cons.mp distinct
    let t := evalBlock (Machine.loadSlot e.1 e.2) m
    have first := raw_loadSlot e.1 e.2 s m sp lo
    have v (a : Load) (h : a ∈ xs) := valid a (List.mem_cons_of_mem _ h)
    obtain ⟨frame,out⟩ := ih t ((first.1 244 (by simp [Ne.symm rule.1])).trans sp) v nd.2
    change _ ∧ _ 
    rw [show loads (e::xs)=Machine.loadSlot e.1 e.2++loads xs from rfl,Merge.Signed.eval_append]
    refine ⟨(first.1.union_trans frame).mono ?_,?_⟩
    · intro j hj; simp [loadWrites,loadReg] at hj ⊢; tauto
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|mem
      · exact (frame _ (by simp only [loadWrites,Finset.mem_insert,List.mem_toFinset]; exact not_or.mpr ⟨rule.2,nd.1⟩)).trans first.2
      · have low := e.1.isLt
        exact (out _ mem).trans (first.1 _ (by simp; omega))

end LinftySVP.Layered.Main.Impl.Terminal.Termination
