import LinftySVP.Layered.Impl.ReduceBasis.MVLayerChoice

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def probe : Text := seqs [Slots.entry Relax.slot Relax.key,op (.load flag Relax.slot),.ifPos flag (seqs oldParts) .skip]
def probeRegs := Relax.inspectWrites ∪ {188,189}
def probeParts := [block [.const Relax.oldWidth 0,.const Relax.improve 1],
  ifLT Relax.key slots probe (op (.const Relax.improve 0))]

theorem probe_path {m d B A p s tb dp a} (h : @TableInput m d B A p s tb dp a) (z : Coeff d) (j : Fin A.size)
    (vec : CoeffAt a dp z) (ix : a Relax.key.val=(j.val : ℤ)) (zeroW : a 193=0) (useW : a 194=1) :
    ∃ b, Physical probe a b ∧ SameOutside probeRegs a b ∧ b Relax.slot.val=(Slots.atIndex tb d j.val : ℤ) ∧
      b 193=(Relax.priorWidth A[j] : ℤ) ∧ b 194=if Relax.better B 0 (C5.score B 0 z) A[j] then 1 else 0 := by
  let k := Slots.atIndex tb d j.val
  have high : 257 < k := by dsimp [k,Slots.atIndex]; have := h.stored.above; omega
  obtain ⟨b,loc,ab,pb⟩ := Slots.entry_path tb d j.val a Relax.slot Relax.key (by decide) h.tablePtr h.matrix.columns ix h.literals.2.1
  let op' : I := .load flag Relax.slot
  let c := (op'.lower bank 0).eval b false
  obtain ⟨fetch, bc⟩ := Physical.atomFrame op' b 47
  let early : Finset ℕ := {47,48,192}
  have ac : SameOutside early a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have hc := h.keep (ac.mono ((show early⊆insertRegs by decide).trans Finset.subset_union_left))
  have old := hc.stored.entries j
  have bp : b 192=(k : ℤ) := pb
  have kept : b k=a k := ab _ (by simp [Relax.slot]; omega)
  have tag : c flag.val=Pop.tag A[j] := by
    simp [c,op',flag,Relax.slot,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,bp,kept,k,Pop.slot_tag (h.stored.entries j)]
  have pc : c Relax.slot.val=(k : ℤ) := (bc _ (by decide)).trans pb
  cases eq : A[j] with
  | none =>
    have off : ¬0 < c flag.val := by norm_num [tag,eq,Pop.tag]
    have reset := (ac.mono (show early⊆insert ctl early from Finset.subset_insert ..)).update (Finset.mem_insert_self ..) 1
    refine ⟨_,loc.seq (fetch.seq ((Physical.no (r := flag) (a := seqs oldParts) off (Physical.skip c)).seq (Physical.skip _))),
      reset.mono (by decide),?_,?_,?_⟩
    · simpa [Relax.slot,show ctl=256 from rfl,Finsupp.update_apply] using pc
    · simpa [Relax.priorWidth] using (reset 193 (by decide)).trans zeroW
    · simpa [Relax.better] using (reset 194 (by decide)).trans useW
  | some e =>
    obtain ⟨w,b⟩ := e
    rw [eq] at old
    have on : 0 < c flag.val := by cases b <;> norm_num [eq,tag,Pop.tag]
    obtain ⟨u,run,cu,cost,result⟩ := old_path hc z w k high pc (vec.bank ac (by decide)) (Or.inr ⟨by omega,old.2⟩)
      ((ac 194 (by decide)).trans useW)
    exact ⟨_,loc.seq (fetch.seq ((Physical.yes (r := flag) (b := (.skip : Text)) on run).seq (Physical.skip _))),
      (ac.mono (by decide)).trans (cu.mono (by decide)),(cu _ (by decide)).trans pc,by simpa [Relax.priorWidth] using cost,
      by simpa [Relax.better] using result⟩

theorem decision_path {m d B A p s tb dp a} (h : @TableInput m d B A p s tb dp a) (z : Coeff d) (j : ℕ)
    (vec : CoeffAt a dp z) (ix : a Relax.key.val=(j : ℤ)) :
    ∃ b, Physical (seqs probeParts) a b ∧ SameOutside probeRegs a b ∧ Relax.Decision B 0 (C5.score B 0 z) A tb j b := by
  let os : Ops := [.const Relax.oldWidth 0,.const Relax.improve 1]
  let b := evalBlock os a
  obtain ⟨init, ab⟩ := Physical.blockFrame os a {193,194}
  let op' : I := .sub flag slots Relax.key
  let c := (op'.lower bank 0).eval b false
  obtain ⟨test, bc⟩ := Physical.atomFrame op' b 47
  let R : Finset ℕ := {47,193,194}
  have ac : SameOutside R a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have n : b 187=(A.size : ℤ) := (ab _ (by decide)).trans h.count
  have k : b 191=(j : ℤ) := (ab _ (by decide)).trans ix
  have guard : c flag.val=(A.size : ℤ)-j := by simp [c,op',slots,Relax.key,flag,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,n,k]
  have cw : c 193=0 := (bc _ (by decide)).trans (by simp [b,os,Relax.oldWidth,Relax.improve,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply])
  have cb : c 194=1 := (bc _ (by decide)).trans (by simp [b,os,Relax.oldWidth,Relax.improve,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply])
  by_cases ok : j < A.size
  · let i : Fin A.size := ⟨j,ok⟩
    obtain ⟨u,run,cu,whereAt,cost,better⟩ := probe_path (h.keep (ac.mono ((show R⊆insertRegs by decide).trans Finset.subset_union_left)))
      z i (vec.bank ac (by decide)) ((ac _ (by decide)).trans ix) cw cb
    have on : 0 < c flag.val := by rw [guard]; omega
    exact ⟨_,init.seq ((test.seq (Physical.yes (r := flag) (b := op (.const Relax.improve 0)) on run)).seq (Physical.skip _)),
      (ac.mono (by decide)).trans cu,by simpa [Array.getElem?_eq_getElem ok,Relax.oldWidth,i] using cost,
      by simpa [Relax.eligible,ok,Array.getElem?_eq_getElem ok,Relax.improve,i] using better,fun _ => whereAt⟩
  · let clear : I := .const Relax.improve 0
    let u := ((clear.lower bank 0).eval c false).update ctl 1
    have run := Physical.instruction clear c (by simp [clear,Named.Op.lower])
    have off : ¬0 < c flag.val := by rw [guard]; omega
    have fr : SameOutside probeRegs a u := ((ac.mono (by decide)).update (by decide : 194∈probeRegs) 0).update (by decide) 1
    refine ⟨u,init.seq ((test.seq (Physical.no (r := flag) (a := probe) off run)).seq (Physical.skip _)),fr,?_,?_,fun i => False.elim (ok i)⟩
    · simp [u,clear,Relax.oldWidth,Relax.improve,Relax.priorWidth,Array.getElem?_eq_none (by omega : A.size ≤ j),
        Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,cw]
    · simp [u,clear,Relax.eligible,ok,Relax.improve,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
