import LinftySVP.Layered.Impl.Terminal.DirectoryChecked
import LinftySVP.Layered.Impl.Terminal.OriginalCatalog

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
open Algorithm Structured Model Kit Termination Compose Search.Terminal
open private Directory.live_inputs Directory.groupArm from LinftySVP.Layered.Impl.Terminal.PlacedLabels

def modelCatalog (x : ScanPacket) (j : Fin x.a.n) (pivot : Model.pivot x.grid.gamma.u=some j) (small : x.grid.gamma.u j < x.grid.gamma.p)
    (src : ℕ) (side : src=x.areas.records ∨ src=x.areas.sortTemp) : x.Catalog :=
  ⟨fun i => ⟨key x i,key_lt x j pivot small i⟩,fun i => ⟨mask x i,mask_lt x i⟩,src,side⟩

theorem Ordered.keep {x : ScanPacket} {src dst : ℕ} {m u : Memory} (h : Ordered x src dst m) (fit : x.Fits)
    (f : ∀ i, 257 < i → u i=m i) : Ordered x src dst u := by
  have low := fit.low; have copy := fit.copy; have left := (bounds x fit).start; have masks := fit.masks
  have above : 257 < src := by rcases h.buffers with ⟨a,b⟩|⟨a,b⟩ <;> omega
  exact ⟨h.buffers,(f _ (by omega)).trans h.source,(f _ (by omega)).trans h.other,
    h.records.keep (fun i lo _ => f i (by omega)),fun i => (f _ (by omega)).trans (h.masks i)⟩

theorem model_report (s : Image) (own : Installed s) (x : ScanPacket) {r : Reduction} {m : Memory}
    (paid : AfterFirst x.a x.w x.grid x.center x.left x.right x.original m) (hc : s.available r x.req x.w)
    (size : sized x.w x.a 8 x.req.payload) :
    ∃ (u : Memory) (k src dst : ℕ), Steps x.w (livePart s) m u k ∧ k ≤ directoryFuel x.a x.total+23 ∧
      SameOutside (reportChanges x.s x.a.n x.left.length x.right.length) m u ∧ u 3=0 ∧ u 25=0 ∧ Ordered x src dst u := by
  have fit := x.fits hc.1.2.1 size
  have top : ctl < x.w.hi := by change 256 < x.w.hi; have := fit.low; have := fit.arena; omega
  have zero : bits (0 : ℤ) ≤ (x.w.env 0).width := Nat.zero_le _
  have one : bits (1 : ℤ) ≤ (x.w.env 0).width := Merge.Rank.address_word x.w (by change 256 < x.w.hi at top; omega : 1 ≤ x.w.hi)
  obtain ⟨head,g,z,neg,page,R⟩ := Directory.live_inputs paid hc.1.2.1 size
  let entry := evalBlock Report.testOps m
  obtain ⟨v,k,src,dst,built,b,f,out⟩ := checked_directory x hc.1.2.1 hc.1.2.2 size page R
  have dir := Steps.ifFalse (r := (120 : Fin 256)) (a := Directory.groupArm) (by change ¬0 < entry 120; change entry 120=0 at z; omega)
    top (show bits (entry 120) ≤ _ from z ▸ zero) built
  let t := v.update ctl 1
  let y := evalBlock noteFlags t
  have wrote := block_frame (D := {3,25}) noteFlags t (by decide)
  have safe : safeBlock x.w noteFlags t := by
    change 256 < x.w.hi at top
    simp [noteFlags,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,zero]; omega
  have reject := Steps.ifFalse (r := (121 : Fin 256)) (a := Machine.reportPair)
    (by change ¬0 < entry 121; change entry 121= -1 at neg; omega) top
    (show bits (entry 121) ≤ _ from neg ▸ one) (dir.seq ((Steps.block _ safe).seq (Steps.skip x.w y)))
  let after := y.update ctl 1
  have report := head.seq (reject.seq (Steps.skip x.w after))
  have status : after 25=0 ∧ after 3=0 := by simp [after,y,noteFlags,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 by rfl]
  have update := Steps.ifFalse (r := (3 : Fin 256)) (a := s.invoke .reportUpdate (s.part .candidate))
    (by change ¬0 < after 3; omega) top (show bits (after 3) ≤ _ from status.2 ▸ zero) (Steps.skip x.w after)
  have on : m 3=1 := by obtain ⟨_,_,_,yes,_⟩ := paid; exact yes
  have full := Steps.ifTrue (r := (3 : Fin 256)) (b := .skip) (by change 0 < m 3; omega) top
    (show bits (m 3) ≤ _ from on ▸ one) (report.seq update)
  have near : SameOutside ({3,25,ctl}:Finset ℕ) v (after.update ctl 1) :=
    ((((SameOutside.refl _ _).update (a := ctl) (by simp) 1).trans (wrote.mono (by decide))).update (by simp) 1).update (by simp) 1
  rw [show livePart s=Image.whenLive (.seq terminalReport (Image.whenLive (s.invoke .reportUpdate (s.part .candidate)))) from by simp [livePart,own.report]]
  have cost : noteFlags.length=2 := rfl
  exact ⟨_,_,src,dst,full,by omega,(g.union_trans f).union_trans near,
    by simpa [Finsupp.update_apply,show ctl=256 by rfl] using status.2,
    by simpa [Finsupp.update_apply,show ctl=256 by rfl] using status.1,
    out.keep fit (fun i hi => near i (by simp [show ctl=256 by rfl]; omega))⟩

theorem model_wallet (x : ScanPacket) {r : Reduction} {m u : Memory} {src dst : ℕ}
    (paid : AfterFirst x.a x.w x.grid x.center x.left x.right x.original m) (fit : x.Fits) (dom : x.req.domain r)
    (f : SameOutside (reportChanges x.s x.a.n x.left.length x.right.length) m u) (off : u 3=0) (ok : u 25=0) (order : Ordered x src dst u) :
    ∃ d : x.Catalog, ScanPacket.LiveData d x.original (reserved x.a x.total) u ∧ d.src=src ∧ d.stream=Radix.rounds x.grid.gamma.p.size (expected x) ∧
      (∀ i : Fin x.total, (d.masks i).val=mask x i) ∧ u (x.s+4)=0 ∧ u (x.s+20)=0 := by
  obtain ⟨_,digits,j,pivot⟩ := Label.terminal_pivot dom.1
  let side : src=x.areas.records ∨ src=x.areas.sortTemp := order.buffers.elim (fun a => Or.inl a.1) (fun a => Or.inr a.1)
  let d := modelCatalog x j pivot (digits j) src side
  have sort : sorted x.s x.areas.records x.areas.sortTemp x.areas.masks x.a.n x.total x.grid.gamma.p u :=
    ⟨d.keys,d.masks,src,dst,order.buffers,order.source,order.other,order.records,order.masks⟩
  obtain ⟨old,st,phase,first,_⟩ := ScanPacket.initial_catalog x fit ⟨m,paid,f,off,ok,sort⟩
  have source : old.src=src := Int.ofNat_inj.mp ((st.backing.slots (14,old.src) (by simp [ScanPacket.Catalog.fields])).symm.trans order.source)
  have bindings : old.fields=d.fields := by simp only [ScanPacket.Catalog.fields,d,modelCatalog,source]
  have fresh : ScanPacket.Backing d u := ⟨fun e he => st.backing.slots e (bindings.symm ▸ he),order.records,order.masks⟩
  exact ⟨d,⟨st.wallet,st.prefix_,fresh,st.cap⟩,rfl,rfl,fun _ => rfl,phase,first⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
