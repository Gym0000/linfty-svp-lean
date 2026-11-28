import LinftySVP.Layered.Impl.ReduceBasis.MVEnumSeed
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumCore
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumCollect

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit C5 ArrayKernel
open private C5.parity_bound from LinftySVP.Layered.Proofs.C5.Voronoi
set_option maxRecDepth 12000

def seedTable {d} (z : Coeff d) : Table d := (Array.replicate (2^d) none).setIfInBounds (C5.parity z) (some (z,true))
def setupFee (d : ℕ) := 4*2^d+d+1
def enumeration {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (z : Coeff d) :=
  C5.enumerateLoop B V t (2^d) (seedTable z)

theorem from_model {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (z : Coeff d) :
    let r := enumeration B V t z
    C5.enumerateFrom B V t z=⟨tableValues r.out,setupFee d+r.localOps,[],r.peak⟩ := by
  simp [C5.enumerateFrom,Bind.bind,Pure.pure,C5.paid,setupFee,enumeration,seedTable,loop_calls]

def fromRegs : Finset ℕ := coreRegs ∪ collectRegs
def fromWrites (d n zp dp tb out : ℕ) := fromRegs ∪ (coreWords d n zp dp tb ∪ words out (n*d))
def seedBill : Ops := [.add aux slots slots,.add aux aux aux,.add aux aux rank,inc aux,.add ledger ledger aux,mov remaining slots]

/-- Keep the entry memories and certificates for the actual clear, seed,
setup, repeat and collect stages together with their final frame and ledger. -/
theorem from_stages {m d B t V p s tp vp zp dp tb a} (h : @Frame m d B t V p s tp vp zp dp tb (2^d) a)
    (z : Coeff d) (vec : CoeffAt a zp z) (ops pk : ℕ) (cash : Ledger a ops pk) (out : ℕ)
    (outReg : a output.val=(out : ℤ)) (separate : tb+(2^d)*(d+1)≤out) :
    let n := 2^d
    let run := enumeration B V t z
    let r := C5.enumerateFrom B V t z
    ∃ b c e f u, Physical Slots.clear a b ∧ Physical seedCurrent b c ∧ Physical (block seedBill) c e ∧
      Physical loop e f ∧ Physical collect f u ∧
      (Frame B t V p s tp vp zp dp tb n b ∧ CoeffAt b zp z) ∧
      (Frame B t V p s tp vp zp dp tb n e ∧ Slots.At (seedTable z) tb e ∧
        e remaining.val=(n : ℤ) ∧ Ledger e (ops+setupFee d) pk) ∧
      (Frame B t V p s tp vp zp dp tb n f ∧ Slots.At run.out tb f ∧ run.out.size=n ∧ f output.val=(out : ℤ)) ∧
      SameOutside (fromWrites d n zp dp tb out) a u ∧ u output.val=(out : ℤ) ∧
      u length.val=(r.out.length : ℤ) ∧ Packed u out r.out ∧ Ledger u (ops+r.localOps) (max pk r.peak) := by
  intro n run r
  let A : Table d := Array.replicate n none
  let k := Slots.atIndex tb d (C5.parity z)
  let core := coreWrites d n zp dp tb
  let D := fromWrites d n zp dp tb out
  have coreSub : core⊆D := Finset.union_subset_union Finset.subset_union_left Finset.subset_union_left
  have hi := h.layout.above
  have ord := h.layout.residual
  have after := h.ordered
  have th : 257<tb := by omega
  obtain ⟨b,clear,ab,empty⟩ := Slots.clear_path tb d n a th h.tablePtr h.input.matrix.columns h.cap h.input.literals
  have tags := Slots.tag_sub tb d n
  have clearSub : Slots.clearRegs ∪ Slots.tagCells tb d n⊆core :=
    Finset.union_subset_union (by decide : Slots.clearRegs⊆coreRegs) (tags.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have hb := h.keep (ab.mono clearSub)
  have zB := vec.untouched ab (by
    intro i; have := i.isLt; have no : zp+i.val∉Slots.clearRegs := by simp [Slots.clearRegs,show ctl=256 from rfl]; omega
    exact Finset.notMem_union.mpr ⟨no,fun hit => by have lo := (Finset.mem_Ico.mp (tags hit)).1; omega⟩)
  have inside : C5.parity z<A.size := by simpa [A,n] using C5.parity_bound z
  obtain ⟨c,seed,bc,tab⟩ := seed_path hb z zB A empty inside
  have keyset : words k (d+1)⊆tableWords d n tb := by
    have valid : C5.parity z<n := C5.parity_bound z
    have lim := Nat.mul_le_mul_right (d+1) (Nat.succ_le_of_lt valid)
    rw [Nat.succ_mul] at lim
    intro i hit; simp [words,k,Slots.atIndex] at hit; simp [tableWords,words]; omega
  have seedSub : seedRegs ∪ words k (d+1)⊆core := Finset.union_subset_union (by decide : seedRegs⊆coreRegs)
    (keyset.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have ac := (ab.mono clearSub).trans (bc.mono seedSub)
  have hc := h.keep ac
  have protect (reg : R) (ca : reg.val∉Slots.clearRegs) (se : reg.val∉seedRegs) : c reg.val=a reg.val := by
    have small := reg.isLt
    have early : reg.val∉tableWords d n tb := by simp [tableWords,words]; omega
    exact (bc _ (Finset.notMem_union.mpr ⟨se,fun e => early (keyset e)⟩)).trans
      (ab _ (Finset.notMem_union.mpr ⟨ca,fun e => early (tags e)⟩))
  let e := evalBlock seedBill c
  have init := Physical.blockRun seedBill c (by simp [seedBill,inc,mov,Named.Op.lower])
  have ce := evalBlock_frame (ops := seedBill) (m := c) (d := ({49,196,216} : Finset ℕ)) (by
    simp [seedBill,aux,ledger,remaining,inc,mov,writesIn,Op.writeAddress,Named.Op.lower,bank])
  have ae := ac.trans (ce.mono ((show ({49,196,216} : Finset ℕ)⊆coreRegs by decide).trans Finset.subset_union_left))
  have he := h.keep ae
  have oldOps : c 216=(ops : ℤ) := (protect ledger (by decide) (by decide)).trans cash.1
  have capacity : c 187=(n : ℤ) := hc.cap
  have rk : c 161=(d : ℤ) := hc.input.matrix.columns
  have budget : Ledger e (ops+setupFee d) pk := by
    refine ⟨?_,(ce _ (by decide)).trans ((protect peak (by decide) (by decide)).trans cash.2)⟩
    simp [e,seedBill,aux,slots,rank,inc,one,ledger,remaining,mov,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,oldOps,capacity,rk,hc.input.literals.2.1,setupFee,n]; ring
  have left : e remaining.val=(n : ℤ) := by simp [e,seedBill,remaining,mov,zero,slots,ledger,aux,inc,one,rank,evalBlock,Named.Op.lower,bank,Op.eval,
    Finsupp.update_apply,capacity,hc.input.literals.1]
  have tabE : Slots.At (seedTable z) tb e := tab.keep ce (by decide)
  obtain ⟨f,repeatRun,ef,tabF,sizeF,billF⟩ := loop_path he n (seedTable z) (by simp [seedTable]) tabE _ _ left budget
  change run.out.size=n at sizeF
  have af := ae.trans ef
  have hf := h.keep af
  have outF := (h.reg af output (by decide)).trans outReg
  obtain ⟨u,collect,fu,len,pack⟩ := collect_path run.out tb out f tabF (by simpa only [sizeF] using separate) hf.tablePtr outF
    hf.input.matrix.columns (sizeF ▸ hf.cap) hf.input.literals
  rw [show r=C5.enumerateFrom B V t z from rfl,from_model]
  have fw : collectRegs ∪ words out (run.out.size*d)⊆D := by
    rw [sizeF]; exact Finset.union_subset_union Finset.subset_union_right Finset.subset_union_right
  have localReg (reg : R) (free : reg.val∉collectRegs) := fu reg.val (Finset.notMem_union.mpr ⟨free,by
    have := reg.isLt; simp [words]; omega⟩)
  exact ⟨b,c,e,f,u,clear,seed,init,repeatRun,collect,⟨hb,zB⟩,⟨he,tabE,left,budget⟩,⟨hf,tabF,sizeF,outF⟩,
    (af.mono coreSub).trans (fu.mono fw),(localReg output (by decide)).trans outF,len,pack,by
      simpa only [run,enumeration,n,Nat.add_assoc] using Ledger.mk ((localReg ledger (by decide)).trans billF.1) ((localReg peak (by decide)).trans billF.2)⟩

theorem from_path {m d B t V p s tp vp zp dp tb a} (h : @Frame m d B t V p s tp vp zp dp tb (2^d) a)
    (z : Coeff d) (vec : CoeffAt a zp z) (ops pk : ℕ) (cash : Ledger a ops pk) (out : ℕ)
    (outReg : a output.val=(out : ℤ)) (separate : tb+(2^d)*(d+1)≤out) :
    let r := C5.enumerateFrom B V t z
    ∃ u, Physical fromCurrent a u ∧ SameOutside (fromWrites d (2^d) zp dp tb out) a u ∧
      u output.val=(out : ℤ) ∧ u length.val=(r.out.length : ℤ) ∧ Packed u out r.out ∧ Ledger u (ops+r.localOps) (max pk r.peak) := by
  intro r
  obtain ⟨b,c,e,f,u,clear,seed,setup,repeatRun,gather,_,_,_,frame,ptr,len,pack,paid⟩ :=
    from_stages h z vec ops pk cash out outReg separate
  exact ⟨u,clear.seq (seed.seq (setup.seq (repeatRun.seq (gather.seq (Physical.skip _))))),frame,ptr,len,pack,paid⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
