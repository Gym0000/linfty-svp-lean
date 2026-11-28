import LinftySVP.Layered.Impl.Terminal.OriginalCatalog
import LinftySVP.Layered.Impl.Terminal.PortState
import LinftySVP.Layered.Impl.Terminal.NextGate

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Directory Search.Terminal Seek
open private Termination.ready_transfer from LinftySVP.Layered.Impl.Terminal.FirstGroupNext

theorem opening_next {x : ScanPacket} (fit : x.Fits) {d : Catalog x} {m : Memory} {b left}
    (h : LiveData d b left m) (nonempty : 0 < x.total) (mode : m (x.s+4)=0) (start : m (x.s+20)=0) (ok : m 25=0) :
    ∃ u j, FuelPath terminalNext m u j ∧ j ≤ groupFuel x.total ∧ Active d u := by
  have low := fit.low; have high := x.w.above
  obtain ⟨width,cap,order⟩ := fit.spill_limit
  have split := fit.split; have top := fit.parent; have tmp := fit.head
  let t := evalBlock Machine.stopTest m
  have test := raw_block Machine.stopTest m (by decide)
  have f := block_frame (D := {8,120}) Machine.stopTest m (by decide)
  have off : t 120=0 := by simp [t,Machine.stopTest,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ok]
  have old (j : ℕ) (hi : 257 < j) := f j (by simp; omega)
  obtain ⟨gate,g,regs,phase,neg⟩ := next_gate ((f 0 (by decide)).trans h.wallet.base) ((old _ high).trans (Packet.head h.wallet.packet))
    ((old _ (by omega)).trans mode) (by decide) (by change x.s+4 < x.w.hi; omega)
  let v := evalBlock Report.testOps t
  have fg := f.union_trans g
  have heap (j : ℕ) (hi : 257 < j) := fg j (by simp [phaseRegs]; omega)
  have fix (slot value : ℕ) (mem : (slot,value) ∈ d.fields) := (heap (x.s+slot) (by omega)).trans (h.backing.slots _ mem)
  have slots : GroupCount.Slots x.s x.a.n 0 x.total x.left.length d.src x.fee x.areas.incumbent (2*x.a.n) v :=
    ⟨regs,(heap _ (by omega)).trans start,fix 30 x.total (by simp [Catalog.fields]),fix 14 _ (by simp [Catalog.fields]),
      fix 10 _ (by simp [Catalog.fields]),fix 9 _ (by simp [Catalog.fields]),fix 8 x.fee (by simp [Catalog.fields]),
      (heap _ (by change 257 < x.s+1; omega)).trans h.wallet.incumbent,(heap _ (by change 257 < x.s+2; omega)).trans h.wallet.sizeReg⟩
  have room := d.buffer_room fit
  have words : Sort.Pairs v (d.src+2*0) d.stream := h.backing.sorted.keep (fun i lo _ => heap i (by omega))
  obtain ⟨head,tl,eq⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp (d.size.symm ▸ nonempty))
  have len : (head::tl).length=x.total := eq ▸ d.size
  obtain ⟨u,k,run,price,fr,ready,p,limit⟩ := GroupCount.begin_group (head::tl) slots (by omega) low (by omega) (eq ▸ words)
  have a := run.realize
  have begin_ : FuelPath Machine.beginGroup v u k := a
  have skip := begin_.negative (r := (120 : Fin 256)) (a := .seq Machine.startRows Machine.seek)
    (by change ¬0 < v 120; change v 120=0 at phase; omega)
  have choose := skip.negative (r := (121 : Fin 256)) (a := Machine.seqs [block GroupView.resumeOps,Machine.seek])
    (by change ¬0 < v 121; change v 121=(0 : ℤ)-1 at neg; omega)
  let z := (u.update ctl 1).update ctl 1
  have tail := (show FuelPath (block Report.testOps) t v 11 from ⟨x.w,gate⟩).seq (choose.seq (show FuelPath .skip z z 0 from ⟨x.w,Steps.skip x.w z⟩))
  have stop := tail.negative (r := (120 : Fin 256)) (a := Machine.set 4 0) (by change ¬0 < t 120; omega)
  have full := (show FuelPath (block Machine.stopTest) m t 2 from test.realize).seq stop
  have bank : ({8,120}:Finset ℕ) ∪ phaseRegs ⊆ GroupView.navRegs := by decide
  have before := fg.mono (bank.trans (Finset.subset_union_left (s₂ := GroupView.mutableSlots x.s)))
  have cc : ctl ∈ GroupView.navWrites x.s ∪ GroupCount.beginWrites x.s := Finset.mem_union_left _ (Finset.mem_union_left _ (by decide : ctl ∈ GroupView.navRegs))
  have frame := (((before.union_trans fr).update cc 1).update cc 1).update cc 1
  exact ⟨_,_,full,by unfold groupFuel; omega,b,left,h.navigation fit frame,
    Or.inl ⟨0,head,tl,by simpa only [List.drop_zero] using eq,
      Termination.ready_transfer (Termination.ready_transfer (Termination.ready_transfer ready low) low) low,p,limit⟩⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
