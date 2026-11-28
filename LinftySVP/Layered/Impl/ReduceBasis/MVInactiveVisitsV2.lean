import LinftySVP.Layered.Impl.ReduceBasis.MVScanEntriesV2
import LinftySVP.Layered.Impl.ReduceBasis.MVSortMergeCostV2
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumAllScansV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ScanCharge
open Algorithm Structured Kit ArrayKernel C5

/-- The inactive pop branch applies to both an unoccupied tag and a settled
occurrence. Other slots may contain arbitrary pending vectors. -/
theorem pop_inactive (p d n : ℕ) (a : Memory) (hp : 257<p) (h : Header p d n a) (i : Fin n)
    (ix : a 148=(i.val : ℤ)) (inactive : a (Slots.atIndex p d i.val) ≤ 1) :
    Executed.count Pop.visit a=9 := by
  let k := Slots.atIndex p d i.val
  have high : 257<k := by dsimp [k,Slots.atIndex]; omega
  obtain ⟨b,loc,fr,pos⟩ := Slots.entry_path p d i.val a 150 148 (by decide) h.base h.rank ix h.one
  change b 150=(k : ℤ) at pos
  have tag : b k=a k := fr _ (by simp; omega)
  let os : Ops := [.load 151 150,.sub flag 151 one]
  let c := evalBlock os b
  have head := Physical.blockRun os b (by simp [os,Named.Op.lower])
  have off : ¬0<c flag.val := by
    have one' := (fr 45 (by decide)).trans h.one
    simp [c,os,flag,one,Named.Op.lower,bank,evalBlock,Op.eval,Finsupp.update_apply,pos,tag,one']
    omega
  let add := op (.add ledger ledger two)
  have debit := Physical.instruction (.add ledger ledger two) c (by simp [Named.Op.lower])
  change Physical add c _ at debit
  change Physical (block os) b c at head
  have branch := Physical.no (r := flag) (a := Pop.pending) off debit
  have tail := branch.seq (Physical.skip _)
  change Executed.count (.seq _ (.seq (block os) (.seq (.ifPos flag Pop.pending add) .skip))) a=_
  rw [Executed.seq loc (head.seq tail),Executed.seq head tail,Executed.seq branch (Physical.skip _),Executed.skip,
    Executed.no off debit,Executed.atom _ c (by simp [Named.Op.lower]),Executed.block os b (by simp [os,Named.Op.lower])]
  change Executed.count (block _) a+_=9
  rw [Executed.block _ a (by simp [Named.Op.lower])]; rfl

theorem done_vacant (p d n : ℕ) (a : Memory) (hp : 257<p) (h : Header p d n a) (i : Fin n)
    (ix : a 148=(i.val : ℤ)) (empty : a (Slots.atIndex p d i.val)=0) :
    Executed.count Layer.doneItem a=9 := by
  let k := Slots.atIndex p d i.val
  have high : 257<k := by dsimp [k,Slots.atIndex]; omega
  obtain ⟨b,loc,fr,pos⟩ := Slots.entry_path p d i.val a 150 148 (by decide) h.base h.rank ix h.one
  change b 150=(k : ℤ) at pos
  have tag : b k=0 := (fr _ (by simp; omega)).trans empty
  let c := b.update flag.val 0
  have fetch : Physical (op (.load flag 150)) b c := by
    simpa [c,op,Named.Op.lower,bank,Op.eval,pos,tag] using Physical.instruction (.load flag 150) b (by simp [Named.Op.lower])
  let os : Ops := [inc ledger,.const Layer.finished 0]
  have debit := Physical.blockRun os c (by simp [os,inc,Named.Op.lower])
  let present := seqs [op (.add 151 150 one),coeffWidth 151 139,op (.add widthArg wb 139),charge,
    scoreCode zero 151,qle metric Layer.lower .skip (op (.const Layer.finished 0))]
  have off : ¬0<c flag.val := by simp [c]
  have branch := Physical.no (r := flag) (a := present) off debit
  have tail := branch.seq (Physical.skip _)
  change Executed.count (.seq _ (.seq (op (.load flag 150)) (.seq (.ifPos flag present (block os)) .skip))) a=_
  rw [Executed.seq loc (fetch.seq tail),Executed.seq fetch tail,Executed.seq branch (Physical.skip _),Executed.skip,
    Executed.no off debit,Executed.block os c (by simp [os,inc,Named.Op.lower]),
    Executed.atom _ b (by simp [Named.Op.lower])]
  change Executed.count (block _) a+_=9
  rw [Executed.block _ a (by simp [Named.Op.lower])]; rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ScanCharge
