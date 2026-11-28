import LinftySVP.Layered.Impl.Terminal.ContinueHeader
import LinftySVP.Layered.Impl.Terminal.GroupBeginChecked
import LinftySVP.Layered.Impl.Terminal.CatalogOpening

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Directory Search.Terminal Seek

theorem checked_opening {x : ScanPacket} {r : Reduction} (dom : x.req.domain r) (width : x.req.widthOK) (size : sized x.w x.a 8 x.req.payload)
    (fit : x.Fits) {d : Catalog x} {m : Memory} {b left} (h : LiveData d b left m)
    (mode : m (x.s+4)=0) (start : m (x.s+20)=0) (ok : m 25=0) :
    ∃ u j, Steps x.w terminalNext m u j ∧ j ≤ 21*GroupCount.Priced.firstSize d.stream+102 ∧
      SameOutside (GroupView.navWrites x.s ∪ GroupCount.beginWrites x.s) m u ∧ LiveData d b left u ∧
      GroupCount.Begins x.s x.a.n 0 x.left.length x.fee x.areas.incumbent (2*x.a.n) d.stream u := by
  have low := fit.low; have high := x.w.above
  obtain ⟨space,cap,order⟩ := fit.spill_limit
  have split := fit.split; have top := fit.parent; have tmp := fit.head
  let t := evalBlock Machine.stopTest m
  have cap' : 256 < x.w.hi := by omega
  obtain ⟨test,f,off⟩ := continue_header (w := x.w) ok cap'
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
  obtain ⟨env,data⟩ := GroupCount.Priced.original_limits x dom width fit size d
  obtain ⟨u,k,run,price,fr,begins⟩ := GroupCount.Priced.begin_group d.stream slots (by simp [d.size]) low (by omega) words env
    (by simpa only [List.drop_zero] using data 0) (by omega) fit.width
  change v 120=0 at phase; change v 121=(0 : ℤ)-1 at neg; change t 120=0 at off
  have no := Steps.ifFalse (r := (120 : Fin 256)) (a := .seq Machine.startRows Machine.seek)
    (by change ¬0 < v 120; omega) cap' (show bits (v 120) ≤ _ from phase ▸ Nat.zero_le _) run
  have nw : bits (v 121) ≤ (x.w.env 0).width := neg ▸ Merge.Rank.address_word x.w (by omega : 1 ≤ x.w.hi)
  have choose := Steps.ifFalse (r := (121 : Fin 256)) (a := Machine.seqs [block GroupView.resumeOps,Machine.seek])
    (by change ¬0 < v 121; omega) cap' nw no
  have stop := Steps.ifFalse (r := (120 : Fin 256)) (a := Machine.set 4 0) (by change ¬0 < t 120; omega) cap'
    (show bits (t 120) ≤ _ from off ▸ Nat.zero_le _) (gate.seq (choose.seq (Steps.skip x.w _)))
  have bank : ({8,120}:Finset ℕ) ∪ phaseRegs ⊆ GroupView.navRegs := by decide
  have before := fg.mono (bank.trans (Finset.subset_union_left (s₂ := GroupView.mutableSlots x.s)))
  have cc : ctl ∈ GroupView.navWrites x.s ∪ GroupCount.beginWrites x.s := Finset.mem_union_left _ (Finset.mem_union_left _ (by decide : ctl ∈ GroupView.navRegs))
  have frame := (((before.union_trans fr).update cc 1).update cc 1).update cc 1
  exact ⟨_,_,test.seq stop,by omega,frame,h.navigation fit frame,GroupView.begins_back (GroupView.begins_back (GroupView.begins_back begins low) low) low⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
