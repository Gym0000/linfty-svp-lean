import LinftySVP.Layered.Impl.ReduceBasis.MVConditionInitial
import LinftySVP.Algorithm.SpaceFromTime

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.RegisterRestore
open Algorithm Structured Kit ArrayKernel
open private Algorithm.bits_add_bound Algorithm.bits_sub_bound Algorithm.bits_mul_bound Algorithm.bits_emod_bound
  from LinftySVP.Algorithm.SpaceFromTime

private theorem update_bound (u : Memory) (j i : ℕ) (z : ℤ) (fee : ℕ) (hz : bits z≤fee) :
    (u.update j z) i=u i ∨ bits ((u.update j z) i)≤fee := by
  by_cases e : i=j
  · subst i; right; simpa using hz
  · left; simp [Finsupp.update_apply,e]

/-- Rewriting a word pays for the magnitude of the new value, including
indirect loads/stores, multiplication and Euclidean division. -/
theorem write_bound (o : Instr) (u : Memory) (pc i : ℕ) :
    (o.exec pc u).2 i=u i ∨ bits ((o.exec pc u).2 i) ≤ instructionCost u o := by
  cases o with
  | const d z => apply update_bound; change _≤1+addressBits d+bits z; omega
  | add d a b =>
    apply update_bound
    have h := Algorithm.bits_add_bound (u a) (u b) (L := bits (u a)+bits (u b)) (by omega) (by omega)
    change _≤1+addressBits d+addressBits a+addressBits b+bits (u a)+bits (u b); omega
  | sub d a b =>
    apply update_bound
    have h := Algorithm.bits_sub_bound (u a) (u b) (L := bits (u a)+bits (u b)) (by omega) (by omega)
    change _≤1+addressBits d+addressBits a+addressBits b+bits (u a)+bits (u b); omega
  | mul d a b =>
    apply update_bound
    have h := Algorithm.bits_mul_bound (u a) (u b)
    change _≤1+addressBits d+addressBits a+addressBits b+(bits (u a)+1)*(bits (u b)+1); nlinarith
  | ediv d a b =>
    apply update_bound
    have h : bits (u a/u b)≤bits (u a) := Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)
    change _≤1+addressBits d+addressBits a+addressBits b+(bits (u a)+1)*(bits (u b)+1); nlinarith
  | emod d a b =>
    apply update_bound
    have h := Algorithm.bits_emod_bound (u a) (u b)
    change _≤1+addressBits d+addressBits a+addressBits b+(bits (u a)+1)*(bits (u b)+1); nlinarith
  | load d a =>
    apply update_bound; change _≤1+addressBits d+addressBits a+bits (u a)+bits (u (u a).toNat); omega
  | store a v =>
    apply update_bound; change _≤1+addressBits a+addressBits v+bits (u a)+bits (u v); omega
  | halt | jmpPos _ _ | randBit _ => exact Or.inl rfl

private theorem one (P : Program) (s t : State) (i : ℕ) (reach : t∈(step P s).support) :
    t.mem i=s.mem i ∨ bits (t.mem i)≤t.time := by
  unfold step FasterSVP.RAM.step at reach
  split at reach
  · obtain rfl := (PMF.mem_support_pure_iff _ _).mp reach; exact Or.inl rfl
  · split at reach
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp reach; exact Or.inl rfl
    · obtain rfl := (PMF.mem_support_pure_iff _ _).mp reach; exact Or.inl rfl
    · rename_i d _
      obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reach
      change (s.mem.update d (if b then 1 else 0)) i = s.mem i ∨
        bits ((s.mem.update d (if b then 1 else 0)) i) ≤ s.time+(1+addressBits d)
      apply update_bound
      have h : bits (if b then (1 : ℤ) else 0)≤1 := by cases b <;> decide
      omega
    · rename_i o _ _ _
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp reach
      exact (write_bound o s.mem s.pc i).imp id (fun h => h.trans (Nat.le_add_left ..))

theorem run_word (P : Program) (j i : ℕ) (s v : State) (hit : v∈(run P j s).support) :
    v.mem i=s.mem i ∨ bits (v.mem i)≤v.time := by
  induction j generalizing s v with
  | zero => obtain rfl := (PMF.mem_support_pure_iff _ _).mp hit; exact Or.inl rfl
  | succ j ih =>
    obtain ⟨a,ha,hv⟩ := (PMF.mem_support_bind_iff _ _ _).mp hit
    rcases ih a v hv with e|cost
    · rw [e]
      exact (one P s a i ha).imp id (fun h => h.trans (run_resources_mono P j a v hv).1)
    · exact Or.inr cost

/-- A protected incoming word too large to rewrite retains its original
value at every prefix of this particular returning execution. -/
theorem every_prefix {w t u v k} (h : Steps w t u v k) (i : ℕ) (same : v i=u i)
    (large : w.unit (lowered t).size*k<bits (u i)) (j : ℕ) (bound : j≤k)
    (a : State) (reach : a∈(run (fragment ctl (lowered t) 0) j ⟨0,u,false,0,0⟩).support) :
    a.mem i=u i := by
  let P := fragment ctl (lowered t) 0
  let s : State := ⟨0,u,false,0,0⟩
  obtain ⟨z,hm,_,_,finish⟩ := h s rfl
  have span := finish P rfl (At.self _) (lowered t).size (by simp [s])
  obtain ⟨b,hb⟩ := (run P (k-j) a).support_nonempty
  have endState : b∈(run P k s).support := by
    rw [show k=j+(k-j) by omega,run_add]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨a,reach,hb⟩
  rw [span.run] at endState
  have eqb : b=z := (PMF.mem_support_pure_iff _ _).mp endState
  subst b
  rcases run_word P (k-j) i a z hb with eq|cost
  · exact eq.symm.trans ((congrArg (fun m : Memory => m i) hm).trans same)
  · rw [hm,same] at cost
    have limit : z.time≤w.unit (lowered t).size*k := by simpa [s] using span.time
    omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.RegisterRestore
