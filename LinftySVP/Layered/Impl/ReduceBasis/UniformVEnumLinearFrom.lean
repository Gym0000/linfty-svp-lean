import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumLinearWords
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInFrom

/-! The clearing, seeding, billing and collection around Enum.loop. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open UniformPrepared (FragmentIn)
open private C5.parity_bound from LinftySVP.Layered.Proofs.C5.Voronoi
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

section
variable {m d : ℕ} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp ops pk T X : ℕ)

theorem seededW₂ {Q : Memory → Prop} {r : Text} (lay : Walk.Arrangement B V p s tp vp zp (zp+d))
    (topT : Enum.past zp m d ≤ T) (wide : enumWords₂ B t V ops pk+T.size+2 ≤ X)
    (rest : FragW r (Enum.fromWrites d (2^d) zp (zp+d+2*m) (Enum.firstSlot zp m d) (Enum.valuesBase zp m d (2^d)))
      (SeededAt B t V p s tp vp zp ops pk) Q T X) :
    FragW (.seq Slots.clear (.seq Enum.seedCurrent (.seq (Layered.block Enum.seedBill) r)))
      (Enum.fromWrites d (2^d) zp (zp+d+2*m) (Enum.firstSlot zp m d) (Enum.valuesBase zp m d (2^d)))
      (UniformVEnum.FromInput B t V p s tp vp zp (zp+d+2*m) (Enum.firstSlot zp m d)
        (Enum.valuesBase zp m d (2^d)) (C5.cvp B V t).out (ops+(C5.cvp B V t).localOps) (max pk (C5.cvp B V t).peak))
      Q T X := by
  obtain ⟨e,big⟩ := past_facts zp m d
  have hz := lay.above
  have cap : 257 ≤ T := by omega
  have addrW : T.size ≤ X := by omega
  have zw : zwidth (C5.cvp B V t).out ≤ enumWords₂ B t V ops pk :=
    (cvp_out_width B V t).trans ((peak_le_base B t V).trans (by have := base_le_enumWords₂ B t V ops pk; omega))
  have dw : d ≤ enumBase B t V := by have := width_le_base B t V; unfold C5.width at this; omega
  have db := base_le_enumWords₂ B t V ops pk
  let dp := zp+d+2*m
  let tb := Enum.firstSlot zp m d
  let n := 2^d
  let F := Enum.Frame B t V p s tp vp zp dp tb n
  let z := (C5.cvp B V t).out
  have inside : C5.parity z<2^d := C5.parity_bound _
  let A : Table d := Array.replicate n none
  let k := Slots.atIndex tb d (C5.parity z)
  let core := Enum.coreWrites d n zp dp tb
  have r2 : zp+d ≤ dp := by omega
  have r3 : dp+d ≤ tb := by simp [dp,tb,Enum.firstSlot]
  have th : 257<tb := by omega
  have tags := Slots.tag_sub tb d n
  have clearSub : Slots.clearRegs ∪ Slots.tagCells tb d n⊆core :=
    Finset.union_subset_union (by decide : Slots.clearRegs⊆Enum.coreRegs)
      (tags.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have keyset : words k (d+1)⊆Enum.tableWords d n tb := by
    have lim := Nat.mul_le_mul_right (d+1) (Nat.succ_le_of_lt inside)
    rw [Nat.succ_mul] at lim
    intro i hit; simp [words,k,Slots.atIndex] at hit; simp [Enum.tableWords,words,n]; omega
  have seedSub : Enum.seedRegs ∪ words k (d+1)⊆core := Finset.union_subset_union (by decide : Enum.seedRegs⊆Enum.coreRegs)
    (keyset.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have tbT : tb+n*(d+1) ≤ T := by simp only [tb,n,Enum.firstSlot]; omega
  let S1 (a : Memory) := F a ∧ CoeffAt a zp z ∧ Slots.At A tb a ∧ a Enum.output.val=(Enum.valuesBase zp m d n : ℤ) ∧
    Ledger a (ops+(C5.cvp B V t).localOps) (max pk (C5.cvp B V t).peak)
  have f1 : FragW Slots.clear core (UniformVEnum.FromInput B t V p s tp vp zp dp tb (Enum.valuesBase zp m d n) z
      (ops+(C5.cvp B V t).localOps) (max pk (C5.cvp B V t).peak)) S1 T X := by
    apply (((clearRuns tb d n T X th cap tbT addrW F (fun _ f => f.tablePtr) (fun _ f => f.input.matrix.columns)
      (fun _ f => f.cap) (fun _ f => f.input.literals)).withFragment (UniformPreparedReps.clearU tb d n th F
      (fun _ f => f.tablePtr) (fun _ f => f.input.matrix.columns) (fun _ f => f.cap) (fun _ f => f.input.literals))).weaken
      (fun _ h => h.frame) (fun _ => id)).retain clearSub
    intro a b h fr q
    have hb := h.frame.keep (fr.mono clearSub)
    refine ⟨hb,h.vector.untouched fr ?_,q,(h.frame.reg (fr.mono clearSub) Enum.output (by decide)).trans h.output,
      h.bill.keep fr ?_ ?_⟩
    · intro i
      have := i.isLt
      have no : zp+i.val∉Slots.clearRegs := by simp [Slots.clearRegs,show ctl=256 from rfl]; omega
      exact Finset.notMem_union.mpr ⟨no,fun hit => by have lo := (Finset.mem_Ico.mp (tags hit)).1; omega⟩
    · exact Finset.notMem_union.mpr ⟨by decide,fun hit => by have lo := (Finset.mem_Ico.mp (tags hit)).1; omega⟩
    · exact Finset.notMem_union.mpr ⟨by decide,fun hit => by have lo := (Finset.mem_Ico.mp (tags hit)).1; omega⟩
  let Df := Enum.fromWrites d n zp dp tb (Enum.valuesBase zp m d n)
  have cf : core ⊆ Df := Finset.union_subset_union Finset.subset_union_left Finset.subset_union_left
  let S2 (a : Memory) := F a ∧ Slots.At (A.setIfInBounds (C5.parity z) (some (z,true))) tb a ∧
    a Enum.output.val=(Enum.valuesBase zp m d n : ℤ) ∧ Ledger a (ops+(C5.cvp B V t).localOps) (max pk (C5.cvp B V t).peak)
  have zb : zwidth z ≤ enumBase B t V := (cvp_out_width B V t).trans (peak_le_base B t V)
  have hzs : addressBits zp ≤ T.size := Nat.size_le_size (by omega)
  have hds : addressBits d ≤ d := size_le_self d
  have f2 : FragW Enum.seedCurrent core S1 S2 T X := by
    have inA : C5.parity z<A.size := by simpa [A,n] using inside
    apply ((seedRuns z zp tb n T X hz (by omega) inside cap tbT addrW (by omega)
      (fun i => (C5.Widths.coeff_word z i).trans (by omega)) (fun a => F a ∧ CoeffAt a zp z ∧ Slots.At A tb a)
      (fun _ h => h.1.currentPtr) (fun _ h => h.1.input.matrix.columns) (fun _ h => h.1.tablePtr)
      (fun _ h => h.1.input.literals) (fun _ h => h.2.1)).withFragment
      (UniformVEnum.seedU B t V p s tp vp zp dp tb n z A inA)).weaken (P' := S1)
      (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) (fun _ => id) |>.retain seedSub
    intro a b h fr q
    refine ⟨h.1.keep (fr.mono seedSub),q,(h.1.reg (fr.mono seedSub) Enum.output (by decide)).trans h.2.2.2.1,
      h.2.2.2.2.keep fr ?_ ?_⟩
    · exact Finset.notMem_union.mpr ⟨by decide,fun hit => by simp [words,k,Slots.atIndex] at hit; omega⟩
    · exact Finset.notMem_union.mpr ⟨by decide,fun hit => by simp [words,k,Slots.atIndex] at hit; omega⟩
  have ledW : (ops+(C5.cvp B V t).localOps+Enum.setupFee d).size ≤ X := by
    have e2 := enumerate_localOps B V t
    have l1 := Nat.size_le_size (show ops+(C5.cvp B V t).localOps+Enum.setupFee d ≤ ops+(C5.enumerate B V t).localOps by omega)
    have l2 := ledger_le_enumWords₂ B t V ops pk
    omega
  have billSub : ({49,196,216} : Finset ℕ) ⊆ core := (by decide : ({49,196,216} : Finset ℕ) ⊆ Enum.coreRegs).trans Finset.subset_union_left
  have f3 : FragW (Layered.block Enum.seedBill) core S2 (SeededAt B t V p s tp vp zp ops pk) T X := by
    apply ((billRuns d (ops+(C5.cvp B V t).localOps) T X cap ledW
      (fun c => c slots.val=((2^d : ℕ) : ℤ) ∧ c rank.val=(d : ℤ) ∧ Literals c ∧
        Ledger c (ops+(C5.cvp B V t).localOps) (max pk (C5.cvp B V t).peak))
      (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2.1) (fun _ h => h.2.2.2.1)).withFragment
      (UniformVEnum.seedBillU d (ops+(C5.cvp B V t).localOps) (max pk (C5.cvp B V t).peak))).weaken (P' := S2)
      (fun _ h => ⟨h.1.cap,h.1.input.matrix.columns,h.1.input.literals,h.2.2.2⟩) (fun _ => id) |>.retain billSub
    intro a b h fr q
    exact ⟨h.1.keep (fr.mono billSub),h.2.1.keep fr (by decide),(fr _ (by decide)).trans h.2.2.1,q.1,q.2⟩
  exact (f1.retain cf (fun _ _ _ _ h => h)).seq ((f2.retain cf (fun _ _ _ _ h => h)).seq
    ((f3.retain cf (fun _ _ _ _ h => h)).seq rest))

theorem fromRuns₂ (lay : Walk.Arrangement B V p s tp vp zp (zp+d)) (topT : Enum.past zp m d ≤ T)
    (wide : enumWords₂ B t V ops pk+T.size+2 ≤ X)
    (loop : RunsW Enum.loop (UniformVEnum.LoopInput B t V p s tp vp zp (zp+d+2*m) (Enum.firstSlot zp m d) (2^d)
      ⟨2^d,Enum.seedTable (C5.cvp B V t).out,ops+(C5.cvp B V t).localOps+Enum.setupFee d,max pk (C5.cvp B V t).peak⟩) T X) :
    RunsW Enum.fromCurrent (UniformVEnum.FromInput B t V p s tp vp zp (zp+d+2*m) (Enum.firstSlot zp m d)
      (Enum.valuesBase zp m d (2^d)) (C5.cvp B V t).out (ops+(C5.cvp B V t).localOps) (max pk (C5.cvp B V t).peak)) T X := by
  obtain ⟨e,big⟩ := past_facts zp m d
  have hz := lay.above
  have cap : 257 ≤ T := by omega
  have addrW : T.size ≤ X := by omega
  have db := base_le_enumWords₂ B t V ops pk
  let F := Enum.Frame B t V p s tp vp zp (zp+d+2*m) (Enum.firstSlot zp m d) (2^d)
  let Df := Enum.fromWrites d (2^d) zp (zp+d+2*m) (Enum.firstSlot zp m d) (Enum.valuesBase zp m d (2^d))
  let run := Enum.enumeration B V t (C5.cvp B V t).out
  have cf : Enum.coreWrites d (2^d) zp (zp+d+2*m) (Enum.firstSlot zp m d) ⊆ Df :=
    Finset.union_subset_union Finset.subset_union_left Finset.subset_union_left
  let S4 (a : Memory) := F a ∧ Slots.At run.out (Enum.firstSlot zp m d) a ∧ run.out.size=2^d ∧
    a Enum.output.val=(Enum.valuesBase zp m d (2^d) : ℤ)
  have f4 : FragW Enum.loop Df (SeededAt B t V p s tp vp zp ops pk) S4 T X := by
    apply ((loop.withFragment (UniformVEnum.enumerateLoopU B t V p s tp vp zp (zp+d+2*m) (Enum.firstSlot zp m d) (2^d) (2^d)
      (Enum.seedTable (C5.cvp B V t).out) (ops+(C5.cvp B V t).localOps+Enum.setupFee d) (max pk (C5.cvp B V t).peak))).weaken
      (fun _ h => ⟨h.1,by simp [Enum.seedTable],h.2.1,h.2.2.2.2,h.2.2.2.1⟩) (fun _ => id)).retain cf
    intro a b h fr q
    exact ⟨h.1.keep fr,q.1,q.2.1,(h.1.reg fr Enum.output (by decide)).trans h.2.2.1⟩
  have f5 : FragW Enum.collect Df S4 (fun _ => True) T X := by
    by_cases sz : run.out.size=2^d
    · have th : 257<Enum.firstSlot zp m d := by simp [Enum.firstSlot]; omega
      have vals : ∀ x∈tableValues run.out, ∀ i, bits (x i) ≤ X := fun x hx i =>
        (C5.Widths.coeff_word x i).trans ((enumerate_out_tableW B V t x hx).trans
          (by have := peak_le_base B t V; omega))
      have sep : Enum.firstSlot zp m d+run.out.size*(d+1) ≤ Enum.valuesBase zp m d (2^d) := by
        rw [sz]; simp [Enum.valuesBase]
      have endAt : Enum.valuesBase zp m d (2^d)+run.out.size*d ≤ T := by
        rw [sz]; simp only [Enum.valuesBase,Enum.firstSlot]; omega
      apply ((FragW.ofIn (collectIn run.out _ _ T X sep th cap endAt addrW vals) le_rfl le_rfl).weaken
        (fun _ h => ⟨h.2.1,h.1.tablePtr,h.2.2.2,h.1.input.matrix.columns,by rw [sz]; exact h.1.cap,h.1.input.literals⟩)
        (fun _ _ => trivial)).retain
      apply Finset.union_subset_union (Finset.subset_union_right)
      rw [sz]; exact Finset.subset_union_right
      · intro _ _ _ _ _; trivial
    · exact FragW.vacuous (fun u h => sz h.2.2.1)
  exact (seededW₂ B t V p s tp vp zp ops pk T X lay topT wide (f4.seq (f5.seq (FragW.skip Df _ T X)))).runs

end

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
