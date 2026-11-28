import LinftySVP.Layered.Impl.Merge.Frame
import LinftySVP.Layered.Impl.Merge.Machine

/-! Save/restore of the 31 caller registers across the two guard calls.
The source list can contain repeated values, and unused bank and arena words
are unconstrained. Both directions consume two actual instructions per word. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Spill
open Algorithm Structured Kit

private def region (base len : ℕ) (rs : List Machine.Reg) (load : Bool) : Finset ℕ :=
  insert 20 (if load then (rs.map Fin.val).toFinset else cellRange base len)

private def one (load : Bool) (r : Machine.Reg) : Ops :=
  [if load then .load r 20 else .store 20 r,.add 20 20 13]

private def writeMem (load : Bool) (r : Machine.Reg) (p : ℕ) (v : ℤ) (m : Memory) :=
  (m.update (if load then r.val else p) v).update 20 (p+1 : ℕ)

private theorem addr_word (w : Window) {p : ℕ} (h : p ≤ w.hi) : addressBits p ≤ (w.env 0).width :=
  (cast_bits_le h).trans (by simp [Window.env]; omega)

private theorem single {w : Window} {m : Memory} {p : ℕ} {r : Machine.Reg} {z : ℤ}
    (load : Bool) (high : 257 < p) (room : p < w.hi) (lo : 40 ≤ r.val) (hi : r.val < 71)
    (ptr : m 20 = p) (unit : m 13 = 1)
    (src : (if load then m p else m r.val) = z) (word : bits z ≤ (w.env 0).width) :
    let ops := one load r
    safeBlock w ops m ∧ writesIn (region p 1 [r] load) ops m ∧
      evalBlock ops m = writeMem load r p z m := by
  have pw := addr_word w room.le
  have lit : bits (1:ℤ) ≤ (w.env 0).width := addr_word w (by omega)
  have next : (p : ℤ)+1 = (p+1 : ℕ) := by omega
  cases load <;>
    simp_all [one,safeBlock,safeOp,writesIn,region,cellRange,evalBlock,writeMem,Named.Op.lower,
      bank,Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,operands,Finsupp.update_apply]
  all_goals (repeat' apply And.intro) <;> first | omega | ((repeat' split) <;> first | omega | assumption | rfl)

private theorem eval_append (a b : Ops) (m : Memory) :
    evalBlock (a++b) m = evalBlock b (evalBlock a m) := by
  induction a generalizing m <;> simp [evalBlock, *]

private theorem safe_append {w a b m} (first : safeBlock w a m) (rest : safeBlock w b (evalBlock a m)) :
    safeBlock w (a++b) m := by
  induction a generalizing m with
  | nil => exact rest
  | cons x xs ih => exact ⟨first.1,first.2.1,ih first.2.2 rest⟩

private theorem writes_append {d a b m} (f : writesIn d a m) (g : writesIn d b (evalBlock a m)) :
    writesIn d (a++b) m := by
  induction a generalizing m with
  | nil => exact g
  | cons _ _ ih => exact ⟨f.1,ih f.2 g⟩

private theorem writes_mono {d e ops m} (f : writesIn d ops m) (sub : d ⊆ e) : writesIn e ops m := by
  induction ops generalizing m with
  | nil => trivial
  | cons _ _ ih => exact ⟨sub f.1,ih f.2⟩

private theorem firstRegion (p : ℕ) (r : Machine.Reg) (rs : List Machine.Reg) (load : Bool) :
    region p 1 [r] load ⊆ region p (rs.length+1) (r::rs) load := by
  cases load <;> intro i <;> simp [region,cellRange] <;> omega

private theorem tailRegion (p : ℕ) (r : Machine.Reg) (rs : List Machine.Reg) (load : Bool) :
    region (p+1) rs.length rs load ⊆ region p (rs.length+1) (r::rs) load := by
  cases load with
  | false => intro i; simp [region,cellRange]; omega
  | true =>
    change insert 20 (rs.map Fin.val).toFinset ⊆ insert 20 ((r::rs).map Fin.val).toFinset
    simp only [List.map_cons,List.toFinset_cons]
    exact Finset.insert_subset_insert 20 (Finset.subset_insert _ _)

private theorem regRange (r : Machine.Reg) (hr : r ∈ Machine.savedRegs) : 40 ≤ r.val ∧ r.val < 71 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have lt : i < 31 := List.mem_range.mp hi
  simp [Fin.ofNat,Nat.mod_eq_of_lt (by omega : 40+i < 256)]; omega

private theorem spill_cons (load : Bool) (r : Machine.Reg) (rs : List Machine.Reg) :
    Machine.spill load (r::rs) = one load r ++ Machine.spill load rs := rfl

private theorem save_all {w : Window} (rs : List Machine.Reg) (p : ℕ) (m : Memory)
    (range : ∀ r ∈ rs, 40 ≤ r.val ∧ r.val < 71) (high : 257 < p) (room : p+rs.length ≤ w.hi)
    (ptr : m 20 = p) (unit : m 13 = 1) (words : ∀ r ∈ rs, bits (m r.val) ≤ (w.env 0).width) :
    let t := Machine.spill false rs
    let z := evalBlock t m
    safeBlock w t m ∧ writesIn (region p rs.length rs false) t m ∧ z 20 = (p+rs.length : ℕ) ∧
      Frame.Stored z p (rs.map fun r => m r.val) := by
  induction rs generalizing p m with
  | nil => exact ⟨trivial,trivial,by simpa [Machine.spill,evalBlock] using ptr,by intro i h; simp at h⟩
  | cons r rs ih =>
    have head := range r (by simp)
    have step := single false high (by simp at room; omega) head.1 head.2 ptr unit rfl (words r (by simp))
    let v := writeMem false r p (m r.val) m
    have eqn : evalBlock (one false r) m = v := step.2.2
    have vone : v 13 = 1 := by simp [v,writeMem,Finsupp.update_apply,unit,show 13 ≠ p by omega]
    have tail (s : Machine.Reg) (hs : s ∈ rs) : 40 ≤ s.val ∧ s.val < 71 := range s (by simp [hs])
    have vals (s : Machine.Reg) (hs : s ∈ rs) : v s.val = m s.val := by
      have bounds := tail s hs
      simp [v,writeMem,Finsupp.update_apply,show s.val ≠ p by omega,show s.val ≠ 20 by omega]
    have tailRoom : p+1+rs.length ≤ w.hi := by simp at room; omega
    obtain ⟨safe,writes,endp,arr⟩ := ih (p+1) v tail (by omega) tailRoom (by simp [v,writeMem]) vone
      (fun s hs => (vals s hs) ▸ words s (by simp [hs]))
    have stay : (evalBlock (Machine.spill false rs) v) p = m r.val := by
      have eq := evalBlock_frame writes p (by simp [region,cellRange]; omega)
      simpa [v,writeMem,Finsupp.update_apply,show p ≠ 20 by omega] using eq
    dsimp only
    rw [spill_cons,eval_append,eqn]
    refine ⟨safe_append step.1 (eqn ▸ safe),
      writes_append (writes_mono step.2.1 (firstRegion ..))
        (eqn ▸ writes_mono writes (tailRegion ..)),by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using endp,?_⟩
    intro i hi
    cases i with
    | zero => simpa using stay
    | succ i =>
      have lt : i < rs.length := by simpa using hi
      have get := arr i (by simpa)
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,vals _ (List.getElem_mem lt)] using get

private theorem restore_all {w : Window} (rs : List Machine.Reg) (p : ℕ) (m : Memory)
    (range : ∀ r ∈ rs, 40 ≤ r.val ∧ r.val < 71) (unique : rs.Nodup)
    (high : 257 < p) (room : p+rs.length ≤ w.hi) (ptr : m 20 = p) (unit : m 13 = 1)
    (words : ∀ i < rs.length, bits (m (p+i)) ≤ (w.env 0).width) :
    let t := Machine.spill true rs
    let z := evalBlock t m
    safeBlock w t m ∧ writesIn (region p rs.length rs true) t m ∧ z 20 = (p+rs.length : ℕ) ∧
      ∀ i (hi : i < rs.length), z rs[i].val = m (p+i) := by
  induction rs generalizing p m with
  | nil => exact ⟨trivial,trivial,by simpa [Machine.spill,evalBlock] using ptr,by intro i h; simp at h⟩
  | cons r rs ih =>
    obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp unique
    have head := range r (by simp)
    have step := single (w := w) true high (by simp at room; omega) head.1 head.2 ptr unit rfl (by simpa using words 0 (by simp))
    let v := writeMem true r p (m p) m
    have eqn : evalBlock (one true r) m = v := step.2.2
    have vptr : v 20 = (p+1 : ℕ) := by simp [v,writeMem]
    have vone : v 13 = 1 := by simp [v,writeMem,Finsupp.update_apply,unit,show 13 ≠ r.val by omega]
    have tail (s : Machine.Reg) (hs : s ∈ rs) : 40 ≤ s.val ∧ s.val < 71 := range s (by simp [hs])
    have mem (i : ℕ) : v (p+1+i) = m (p+(i+1)) := by
      have e : p+1+i = p+(i+1) := by omega
      simp [e,v,writeMem,Finsupp.update_apply,show p+(i+1) ≠ r.val by omega,show p+(i+1) ≠ 20 by omega]
    obtain ⟨safe,writes,endp,regs⟩ := ih (p+1) v tail uniq (by omega) (by simp at room; omega) vptr vone
      (fun i hi => (mem i) ▸ words (i+1) (by simpa))
    have stay : (evalBlock (Machine.spill true rs) v) r.val = m p := by
      have outside : r.val ∉ region (p+1) rs.length rs true := by
        simp only [region,ite_true,Finset.mem_insert,List.mem_toFinset,List.mem_map,not_or]
        exact ⟨by omega,fun ⟨s,hs,eq⟩ => fresh (Fin.ext eq ▸ hs)⟩
      have eq := evalBlock_frame writes r.val outside
      simpa [v,writeMem,Finsupp.update_apply,show r.val ≠ 20 by omega] using eq
    dsimp only
    rw [spill_cons,eval_append,eqn]
    refine ⟨safe_append step.1 (eqn ▸ safe),
      writes_append (writes_mono step.2.1 (firstRegion ..))
        (eqn ▸ writes_mono writes (tailRegion ..)),by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using endp,?_⟩
    intro i hi
    cases i with
    | zero => simpa using stay
    | succ i =>
      exact (regs i (by simpa using hi)).trans (mem i)

/-- Both guard callers save exactly the words the return code later reloads. -/
theorem save_steps {w : Window} {p : ℕ} {m : Memory}
    (high : 257 < p) (room : p+31 ≤ w.hi) (ptr : m 20 = p) (unit : m 13 = 1)
    (width : ∀ r ∈ Machine.savedRegs, bits (m r.val) ≤ (w.env 0).width) :
    let z := evalBlock Machine.save m
    Steps w (block Machine.save) m z 62 ∧ SameOutside (insert 20 (cellRange p 31)) m z ∧
      z 20 = (p+31 : ℕ) ∧ Frame.Stored z p (Machine.savedRegs.map fun r => m r.val) := by
  obtain ⟨safe,writes,endp,arr⟩ := save_all Machine.savedRegs p m regRange high room ptr unit width
  exact ⟨Steps.block _ safe,evalBlock_frame writes,endp,arr⟩

theorem restore_steps {w : Window} {p : ℕ} {m : Memory}
    (high : 257 < p) (room : p+31 ≤ w.hi) (ptr : m 20 = p) (unit : m 13 = 1)
    (width : ∀ i < 31, bits (m (p+i)) ≤ (w.env 0).width) :
    let z := evalBlock Machine.restore m
    Steps w (block Machine.restore) m z 62 ∧ SameOutside (insert 20 (Machine.savedRegs.map Fin.val).toFinset) m z ∧
      z 20 = (p+31 : ℕ) ∧ ∀ i (hi : i < Machine.savedRegs.length), z Machine.savedRegs[i].val = m (p+i) := by
  obtain ⟨safe,writes,endp,regs⟩ := restore_all Machine.savedRegs p m regRange (by decide) high room ptr unit width
  exact ⟨Steps.block _ safe,evalBlock_frame writes,endp,regs⟩

end LinftySVP.Layered.Main.Impl.Merge.Spill
