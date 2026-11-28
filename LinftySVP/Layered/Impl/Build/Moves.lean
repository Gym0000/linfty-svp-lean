import LinftySVP.Layered.Impl.Build.Wire

/-! Bulk copy and scalar frame stores use explicit physical registers and bounded addresses. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.Moves
open Algorithm Structured Model Kit
open Merge.Words

abbrev Reg := Fin 256

def copyRegs (src dst len : Reg) : Text := .seq (block [.add 16 src 149,.add 17 dst 149,.add 18 len 149])
  Leaf.Copy.code

theorem copy_path {w : Window} {m : Memory} (src dst len : Reg) (s d : ℕ) (xs : List ℤ)
    (sreg : 24 < src.val) (dreg : 24 < dst.val) (lreg : 24 < len.val) (zero : m 149 = 0)
    (source : m src.val = s) (dest : m dst.val = d) (count : m len.val = xs.length)
    (sl : 257 < s) (dl : 257 < d) (sh : s+xs.length ≤ w.hi) (dh : d+xs.length ≤ w.hi)
    (apart : d ≤ s ∨ s+xs.length ≤ d) (data : Stored m s xs)
    (wd : ∀ z ∈ xs, bits z ≤ (w.env 0).width) :
    ∃ u, Steps w (copyRegs src dst len) m u (8*xs.length+7) ∧
      SameOutside (Leaf.Copy.writes d xs.length) m u ∧ Stored u d xs := by
  let tr : List Instruction := [.add 16 src 149 s 0,.add 17 dst 149 d 0,.add 18 len 149 xs.length 0]
  have valid : Merge.Words.valid w ({16,17,18} : Finset ℕ) tr m := by
    simp (disch := omega) [tr,Merge.Words.valid,Instruction.legal,Instruction.put,Instruction.dest,Instruction.value,
      Finsupp.update_apply, *] <;> omega
  obtain ⟨safe,wr,eqn⟩ := Merge.Words.trace (by (change 256 < _; omega)) valid
  let ops : Ops := [.add 16 src 149,.add 17 dst 149,.add 18 len 149]
  let t := evalBlock ops m
  change t = _ at eqn
  have fr : SameOutside ({16,17,18} : Finset ℕ) m t := evalBlock_frame wr
  have args : Leaf.Copy.Cursor t s d xs.length := by
    rw [eqn]; constructor <;> simp [tr,replay,Instruction.put,Instruction.value,Instruction.dest,Finsupp.update_apply]
  have old := data.keep (u := t) (fun i lo _ => fr i (by simp; omega))
  obtain ⟨u,run,frame,moved⟩ := Leaf.Copy.path sl dl sh dh apart args old wd
  have sub : ({16,17,18} : Finset ℕ) ⊆ Leaf.Copy.writes d xs.length := by
    intro i hi
    exact Finset.mem_union_left _ ((show ({16,17,18} : Finset ℕ) ⊆ Leaf.Copy.bankWrites by decide) hi)
  rw [show 8*xs.length+7 = 3+(8*xs.length+4) by omega]
  exact ⟨_,(Steps.block ops safe).seq run,(fr.mono sub).trans frame,moved⟩

/-- Cursor 170 walks the scalar slots. Register 150 holds literal one. -/
def storeRegs : List Reg → Text
  | [] => .skip
  | r::rs => .seq (block [.store 170 r,.add 170 170 150]) (storeRegs rs)

def storeWrites (p n : ℕ) := insert 170 (Finset.Ico p (p+n))

theorem store_path {w : Window} (xs : List (Reg × ℕ)) (p : ℕ) (m : Memory)
    (base : m 170 = p) (one : m 150 = 1) (lo : 257 < p) (room : p+xs.length ≤ w.hi)
    (inputs : ∀ i ∈ xs, i.1.val ≠ 170 ∧ m i.1.val = i.2 ∧ i.2 ≤ w.hi) :
    ∃ u, Steps w (storeRegs (xs.map Prod.fst)) m u (2*xs.length) ∧ SameOutside (storeWrites p xs.length) m u ∧
      Stored u p (xs.map (fun v => (v.2 : ℤ))) ∧ u 170 = (p+xs.length : ℕ) := by
  induction xs generalizing m p with
  | nil => exact ⟨m,Steps.skip w m,SameOutside.refl _ _,by simp [Stored],by simpa using base⟩
  | cons x xs ih =>
    obtain ⟨r,n⟩ := x
    obtain ⟨ne,source,wb⟩ := inputs _ List.mem_cons_self
    have rest v (hv : v ∈ xs) := inputs v (List.mem_cons_of_mem _ hv)
    have rr := r.isLt
    have bankOK : ctl < w.hi := by change 256 < _; simp only [List.length_cons] at room; omega
    let tr : List Instruction := [.store 170 r p n,.add 170 170 150 p 1]
    have valid : Merge.Words.valid w ({p,170} : Finset ℕ) tr m := by
      simp only [List.length_cons] at room
      simp (disch := omega) [tr,Merge.Words.valid,Instruction.legal,Instruction.put,Instruction.value,
        Instruction.dest,Finsupp.update_apply, *] <;> omega
    obtain ⟨safe,wr,eqn⟩ := Merge.Words.trace bankOK valid
    let t := evalBlock [.store 170 r,.add 170 170 150] m
    change t = _ at eqn
    have fr : SameOutside ({p,170} : Finset ℕ) m t := evalBlock_frame wr
    have ready : t 170 = (p+1 : ℕ) ∧ t p = n := by
      rw [eqn]; simp (disch := omega) [tr,replay,Instruction.put,Instruction.value,Instruction.dest,Finsupp.update_apply]; omega
    obtain ⟨u,run,f,stored,endReg⟩ := ih (p+1) t ready.1 ((fr 150 (by simp; omega)).trans one)
      (by omega) (by simp only [List.length_cons] at room; omega) (fun v hv => by
        have h := rest v hv; have lt := v.1.isLt
        exact ⟨h.1,(fr _ (by simp; omega)).trans h.2.1,h.2.2⟩)
    refine ⟨u,?_,(fr.mono ?_).trans (f.mono ?_),?_,?_⟩
    · simp only [List.map_cons,storeRegs,List.length_cons]
      rw [show 2*(xs.length+1) = 2+2*xs.length by omega]
      exact (Steps.block _ safe).seq run
    · intro i hi
      simp only [storeWrites,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,List.length_cons] at hi ⊢
      omega
    · intro i hi
      simp only [storeWrites,Finset.mem_insert,Finset.mem_Ico,List.length_cons] at hi ⊢; omega
    · intro i hi
      cases i with
      | zero => simpa using (f p (by simp [storeWrites]; omega)).trans ready.2
      | succ i =>
        have hi' : i < (List.map (fun v : Reg × ℕ => (v.2 : ℤ)) xs).length := by simpa using hi
        simpa only [List.map_cons,List.getElem_cons_succ,Nat.add_succ,Nat.succ_add] using stored i hi'
    · simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using endReg

end LinftySVP.Layered.Main.Impl.Build.Moves
