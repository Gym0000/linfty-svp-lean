import LinftySVP.Layered.Impl.Terminal.RawStores
import LinftySVP.Layered.Impl.Terminal.DirectoryBank

/-! The same spill bindings used in the fuel proofs can be consumed with
the original parent envelope. Each concrete load or store takes three
instructions and checks only its effective address and actual operand. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Kit

theorem loads_path {w : Window} {s : ℕ} (ls : List Load) (m : Memory) (sp : m 244=s) (lo : 257<s)
    (ok : ∀ e ∈ ls, e.1.val≠244 ∧ s+e.2 < w.hi ∧ bits (m (s+e.2)) ≤ (w.env 0).width) :
    Steps w (block (loads ls)) m (evalBlock (loads ls) m) (3*ls.length) := by
  induction ls generalizing m with
  | nil => exact Steps.skip _ _
  | cons e ls ih =>
    obtain ⟨ne,cap,word⟩ := ok e List.mem_cons_self
    obtain ⟨run,f,_⟩ := DirectoryBank.load e.1 sp (show m (s+e.2)=_ from rfl) lo cap word
    have old (i : ℕ) (high : 257 < i) := f i (by have := e.1.isLt; simp; omega)
    have ptr := (f 244 (by simp [Ne.symm ne])).trans sp
    have tail := ih _ ptr (fun t ht => ⟨(ok t (List.mem_cons_of_mem _ ht)).1,(ok t (List.mem_cons_of_mem _ ht)).2.1,
      (old (s+t.2) (by omega)).symm ▸ (ok t (List.mem_cons_of_mem _ ht)).2.2⟩)
    change Steps w (block (Machine.loadSlot e.1 e.2++loads ls)) m _ _
    rw [show loads (e::ls)=Machine.loadSlot e.1 e.2++loads ls from rfl,Merge.Signed.eval_append]
    simpa only [List.length_cons,Nat.mul_succ,Nat.add_comm (3*ls.length) 3] using Merge.Sequence.blocks _ _ run tail

theorem stores_path {w : Window} {s : ℕ} (ls : List Save) (m : Memory) (sp : m 244=s) (lo : 257<s)
    (ok : ∀ e ∈ ls, e.2.val≠245 ∧ s+e.1 < w.hi ∧ bits (m e.2.val) ≤ (w.env 0).width) :
    Steps w (block (stores ls)) m (evalBlock (stores ls) m) (3*ls.length) := by
  induction ls generalizing m with
  | nil => exact Steps.skip _ _
  | cons e ls ih =>
    obtain ⟨ne,cap,word⟩ := ok e List.mem_cons_self
    obtain ⟨run,f,_⟩ := DirectoryBank.save e.2 ne sp rfl lo cap word
    have old (r : Fin 256) (ne : r.val≠245) := f r.val (by have := r.isLt; simp [ne]; omega)
    have ptr := (f 244 (by simp; omega)).trans sp
    have tail := ih _ ptr (fun t ht => ⟨(ok t (List.mem_cons_of_mem _ ht)).1,(ok t (List.mem_cons_of_mem _ ht)).2.1,
      (old t.2 (ok t (List.mem_cons_of_mem _ ht)).1).symm ▸ (ok t (List.mem_cons_of_mem _ ht)).2.2⟩)
    change Steps w (block (Machine.saveSlot e.1 e.2++stores ls)) m _ _
    rw [show stores (e::ls)=Machine.saveSlot e.1 e.2++stores ls from rfl,Merge.Signed.eval_append]
    simpa only [List.length_cons,Nat.mul_succ,Nat.add_comm (3*ls.length) 3] using Merge.Sequence.blocks _ _ run tail

end LinftySVP.Layered.Main.Impl.Terminal.Termination
