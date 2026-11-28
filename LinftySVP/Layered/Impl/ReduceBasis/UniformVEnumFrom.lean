import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInit
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumLoop
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumCollect

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open private C5.parity_bound from LinftySVP.Layered.Proofs.C5.Voronoi
set_option maxRecDepth 12000

structure FromInput {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp dp tb out : ℕ)
    (z : Coeff d) (ops pk : ℕ) (a : Memory) : Prop where
  frame : Enum.Frame B t V p s tp vp zp dp tb (2^d) a
  vector : CoeffAt a zp z
  output : a Enum.output.val=(out : ℤ)
  bill : MV.Ledger a ops pk

theorem enumerateFromU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp dp tb out : ℕ)
    (z : Coeff d) (ops pk : ℕ) (separate : tb+(2^d)*(d+1)≤out) :
    let r := C5.enumerateFrom B V t z
    Fragment Enum.fromCurrent (Enum.fromWrites d (2^d) zp dp tb out) (FromInput B t V p s tp vp zp dp tb out z ops pk)
      (fun u => u Enum.output.val=(out : ℤ) ∧ u Enum.length.val=(r.out.length : ℤ) ∧ Packed u out r.out ∧
        MV.Ledger u (ops+r.localOps) (max pk r.peak)) := by
  intro r
  by_cases room : 257<zp ∧ zp+d≤dp ∧ dp+d≤tb
  swap; · exact UniformPreparedScore.vacuous (fun _ h => room ⟨h.frame.layout.above,h.frame.layout.residual,h.frame.ordered⟩)
  have th : 257<tb := by omega
  let n := 2^d
  let A : Table d := Array.replicate n none
  let k := Slots.atIndex tb d (C5.parity z)
  let core := Enum.coreWrites d n zp dp tb
  let F := Enum.Frame B t V p s tp vp zp dp tb n
  have tags := Slots.tag_sub tb d n
  have clearSub : Slots.clearRegs ∪ Slots.tagCells tb d n⊆core :=
    Finset.union_subset_union (by decide : Slots.clearRegs⊆Enum.coreRegs)
      (tags.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have inside : C5.parity z<A.size := by simpa [A,n] using C5.parity_bound z
  have keyset : words k (d+1)⊆Enum.tableWords d n tb := by
    have valid : C5.parity z<n := C5.parity_bound z
    have lim := Nat.mul_le_mul_right (d+1) (Nat.succ_le_of_lt valid)
    rw [Nat.succ_mul] at lim
    intro i hit; simp [words,k,Slots.atIndex] at hit; simp [Enum.tableWords,words]; omega
  have seedSub : Enum.seedRegs ∪ words k (d+1)⊆core := Finset.union_subset_union (by decide : Enum.seedRegs⊆Enum.coreRegs)
    (keyset.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  apply Path.fragment (fun _ h => Enum.from_path h.frame z h.vector ops pk h.bill out h.output separate)
  intro a h
  obtain ⟨b,clear,ab,empty⟩ := Path.run (UniformPreparedReps.clearU tb d n th F (fun _ f => f.tablePtr)
    (fun _ f => f.input.matrix.columns) (fun _ f => f.cap) (fun _ f => f.input.literals)) a (fun j => (h j).frame)
  have hb j := (h j).frame.keep ((ab j).mono clearSub)
  have vb j := (h j).vector.untouched (ab j) (by
    intro i
    have := i.isLt
    have no : zp+i.val∉Slots.clearRegs := by simp [Slots.clearRegs,show ctl=256 from rfl]; omega
    exact Finset.notMem_union.mpr ⟨no,fun hit => by have lo := (Finset.mem_Ico.mp (tags hit)).1; omega⟩)
  obtain ⟨c,seed,bc,tab⟩ := Path.run (seedU B t V p s tp vp zp dp tb n z A inside) b
    (fun j => ⟨hb j,vb j,empty j⟩)
  have ac j := ((ab j).mono clearSub).trans ((bc j).mono seedSub)
  have hc j := (h j).frame.keep (ac j)
  have protect j (r : R) (ca : r.val∉Slots.clearRegs) (se : r.val∉Enum.seedRegs) : c j r.val=a j r.val := by
    have small := r.isLt
    have early : r.val∉Enum.tableWords d n tb := by simp [Enum.tableWords,words]; omega
    exact (bc j _ (Finset.notMem_union.mpr ⟨se,fun e => early (keyset e)⟩)).trans
      (ab j _ (Finset.notMem_union.mpr ⟨ca,fun e => early (tags e)⟩))
  obtain ⟨e,bill,ce,start⟩ := Path.run (seedBillU d ops pk) c (fun j =>
    ⟨(hc j).cap,(hc j).input.matrix.columns,(hc j).input.literals,
      (protect j ledger (by decide) (by decide)).trans (h j).bill.1,(protect j peak (by decide) (by decide)).trans (h j).bill.2⟩)
  have ae j := (ac j).trans ((ce j).mono ((show {49,196,216}⊆Enum.coreRegs by decide).trans (show Enum.coreRegs⊆core from Finset.subset_union_left)))
  have he j := (h j).frame.keep (ae j)
  obtain ⟨f,loop,ef,res⟩ := Path.run (enumerateLoopU B t V p s tp vp zp dp tb n n (Enum.seedTable z) (ops+Enum.setupFee d) pk) e
    (fun j => ⟨he j,by simp [Enum.seedTable,n],(tab j).keep (ce j) (by decide),(start j).2,(start j).1⟩)
  let run := Enum.enumeration B V t z
  by_cases sz : run.out.size=n
  swap; · exact ⟨a,⟨⟨0,0,0⟩,fun _ _ j => (sz (res j).2.1).elim⟩⟩
  have af j := (ae j).trans (ef j)
  have hf j := (h j).frame.keep (af j)
  obtain ⟨u,collect,_,_⟩ := Path.run (collectU run.out tb out (by simpa only [sz] using separate)) f
    (fun j => ⟨(res j).1,(hf j).tablePtr,((h j).frame.reg (af j) Enum.output (by decide)).trans (h j).output,
      (hf j).input.matrix.columns,sz ▸ (hf j).cap,(hf j).input.literals⟩)
  exact ⟨_,clear.seq (seed.seq (bill.seq (loop.seq (collect.seq (Path.skip _)))))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
