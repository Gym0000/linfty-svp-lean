import LinftySVP.Layered.Enumeration.Impl.Radix.Budget
import LinftySVP.Layered.Enumeration.Impl.Radix.Sort
import LinftySVP.Layered.Enumeration.Impl.Radix.Handoff

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Radix
open Algorithm Structured
open LinftySVP.Layered.Main (Input Text Window Protocol Certificate Contract rootWindow packet bank)
open Main.Impl.Kit Main.Model

def fixedText : Text :=
  .seq indexText (.seq Main.Impl.Terminal.Machine.sortRecords (.seq compactText prepareWrite))

/-- Physical proof obligations for the two owned loops. The sorting, handoff,
fuel, and frozen-row transport are discharged below. -/
structure Remaining : Prop where
  index : ∀ (p : Prices) (a : Input) (j : Journal a.n) (m : Memory),
    Descriptor p a m → LogData p a j m →
    ∃ u k, Steps (p.window a) indexText m u k ∧
      k ≤ indexOps a.n (p.keyWidth a) (liveCount j) ∧
      SameOutside (sortFootprint p a) m u ∧ SortInput p a j u
  compact : ∀ (p : Prices) (a : Input) (j : Journal a.n) (m : Memory) (src : ℕ),
    Descriptor p a m → LogData p a j m → SortedData p a j src m →
    ∃ u k, Steps (p.window a) compactText m u k ∧
      k ≤ compactOps a.n (liveCount j) ∧ SameOutside (Finset.range (p.window a).hi) m u ∧
      u 14 = p.vectors a ∧ u 5 = 0 ∧ Write.VectorArena (p.vectors a) a.n (ordered a j.active) u

theorem prepare_path {p : Prices} {a : Input} {m : Memory} (base : m 14 = p.vectors a) (zero : m 5 = 0) :
    Steps (p.window a) prepareWrite m (m.update 0 (p.vectors a)) 1 := by
  have hi := window_low p a
  have width := Write.addrWidth (p.window a) (p.handle_addresses_lt a).2.2.2.1.le
  have safe : safeOp (p.window a) m ((Named.Op.add (0 : Fin 256) 14 5).lower bank 0) := by
    simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,base,zero]
    repeat' apply And.intro
    all_goals first | exact width | exact (literal_width p a (i := 0) (by decide)) | omega
  simpa [prepareWrite,Named.Op.lower,bank,Op.eval,base,zero] using
    Steps.atom (w := p.window a) (.add 0 14 5) (by intro d h; cases h) safe

private theorem tail_prepares {p : Prices} {a : Input} {vs : List (Vec a.n)} {m : Memory}
    (data : Write.VectorArena (p.vectors a) a.n vs m) :
    Write.VectorArena (p.vectors a) a.n vs (m.update 0 (p.vectors a)) := by
  have lo : 0 < p.vectors a := by obtain ⟨_,_,_,eq⟩ := buffers_bounds p a; omega
  exact ⟨by simpa [Finsupp.update_apply,lo.ne'] using data.dimension,
    by simpa [Finsupp.update_apply,show p.vectors a+1 ≠ 0 by omega] using data.count,
    fun i hi => by simpa [Finsupp.update_apply,show p.vectors a+2+i ≠ 0 by omega] using data.data i hi⟩

private theorem run_text (h : Remaining) {p : Prices} {a : Input} {j : Journal a.n} {m : Memory}
    (d : Descriptor p a m) (lg : LogData p a j m) :
    ∃ u k, Steps (p.window a) fixedText m u k ∧ k ≤ rowOps p a (liveCount j) ∧
      SameOutside (Finset.range (p.window a).hi) m u ∧ u 0 = p.vectors a ∧
      Write.VectorArena (p.vectors a) a.n (ordered a j.active) u := by
  have lo := log_low p a; have li := log_index p a
  have law (x : ℕ) (hx : 258 ≤ x) (hy : x < p.indexA a) : x ∉ sortFootprint p a := by
    simp only [sortFootprint,Finset.mem_range,Finset.mem_union,Finset.mem_Ico]; omega
  have ai : 264 < p.indexA a := by unfold rowsBase at li; omega
  obtain ⟨x,k,i,ki,keep,sort⟩ := h.index p a j m d lg
  obtain ⟨y,l,src,s,kl,ys,sorted⟩ := sort_path (lg.keep fun t hl ht => keep t (law t (by omega) ht)) sort
  have both := keep.trans ys
  obtain ⟨z,q,c,kq,zs,base,zero,arena⟩ := h.compact p a j y src
    (d.keep fun t hl ht => both t (law t (by omega) (by omega)))
    (lg.keep fun t hl ht => both t (law t (by omega) ht)) sorted
  exact ⟨z.update 0 (p.vectors a),k+(l+(q+1)),i.seq (s.seq (c.seq (prepare_path base zero))),
    by unfold rowOps; omega,
    ((both.mono (sortFootprint_in_window p a)).trans zs).update (Finset.mem_range.mpr (by have := window_low p a; omega)) _,
    by simp,tail_prepares arena⟩

private def charge (p : Prices) (a : Input) (j : Journal a.n) :=
  (liveCount j+1)*p.callback.atInput a

private def activeProtocol (p : Prices) (a : Input) : Protocol :=
  ⟨Journal a.n, List (Vec a.n), entry p a,writerReady p a,readVectors p a,
    fun j => costed (charge p a j) (ordered a j.active)⟩

private theorem journal_agrees {p : Prices} {a : Input} {j j' : Journal a.n} {m : Memory}
    (h : holds (entry p a j) m) (h' : holds (entry p a j') m) :
    j.active = j'.active ∧ liveCount j = liveCount j' := by
  have left := holds_right (holds_left h); have right := holds_right (holds_left h')
  have d := LogData.ofRep left; have d' := LogData.ofRep right
  exact ⟨(readCollection_of_journal p a j m left).symm.trans (readCollection_of_journal p a j' m right),
    congrArg₂ Nat.sub (Int.ofNat_inj.mp (d.used.symm.trans d'.used)) (Int.ofNat_inj.mp (d.first.symm.trans d'.first))⟩

private def realization (h : Remaining) {p : Prices} {base : Main.Obligations}
    (paid : Covers p radixNeed) (r : ResourceBounds p base) (a : Input) :
    Realization fixedText (activeProtocol p a) (p.window a) (fun j => ordered a j.active) (charge p a) where
  ceiling := rowOps p a (p.slots a)
  paths m hm := by
    obtain ⟨j,hj⟩ := hm
    obtain ⟨d,lg⟩ := entry_data hj
    obtain ⟨u,k,run,cost,keep,baseReg,data⟩ := run_text h d lg
    have ⟨lh,log⟩ := holds_right (holds_left hj)
    obtain ⟨fit,room⟩ := r.write_fits a j _ log
    refine ⟨u,k,run,cost.trans (rowOps_mono p a lg.live_bounds.2),?_⟩
    intro j' F hj'
    obtain ⟨active,live⟩ := journal_agrees hj (holds_left hj')
    refine ⟨?_,?_⟩
    · change holds (writerReady p a (ordered a j'.active) ∗ F) u
      exact writer_handoff hj' (active ▸ fit) (active ▸ room) keep baseReg (active ▸ data)
    · change k ≤ (liveCount j'+1)*p.callback.atInput a
      rw [← live]
      exact cost.trans (rowOps_paid p a _ paid)

theorem writer_decodes (p : Prices) (a : Input) (vs : List (Vec a.n)) (m : Memory)
    (h : holds (writerReady p a vs) m) : readVectors p a m = vs :=
  readsAs_holds (fun _ h => h.2.2.1) h

private theorem lift_entry (p : Prices) (r : Main.Reduction) (a : Input) (m : Memory) :
    (port p r a (rootWindow a) .dedup).entry m → (activeProtocol p a).entry m := by
  rintro ⟨S,d,core,aux,⟨pk,lg,hpk,⟨j,_,_,hj⟩,dis,hc⟩,haux,da,he⟩
  exact ⟨j,d,core,aux,⟨pk,lg,hpk,hj,dis,hc⟩,haux,da,he⟩

private theorem to_frozen_entry {p : Prices} {r : Main.Reduction} {a : Input}
    {j : Journal a.n} {m : Memory} (h : holds (entry p a j) m) :
    (port p r a (rootWindow a) .dedup).entry m := by
  obtain ⟨d,core,aux,⟨pk,lg,hpk,hj,dis,hc⟩,haux,da,he⟩ := h
  exact ⟨j.active,d,core,aux,⟨pk,lg,hpk,⟨j,hj.1,rfl,hj⟩,dis,hc⟩,haux,da,he⟩

private def fixedCert (h : Remaining) (s : Image) (paid : Covers s.prices radixNeed)
    (r : ResourceBounds s.prices s.base) :
    s.CodeCert .radixDedup fixedText := by
  intro a w q ok
  cases q
  have eq : w = rootWindow a := ok.2.2
  subst w
  let R := realization h paid r a
  let C := R.certificate
  exact ofReturning _ C.exec (lift_entry s.prices s.base.image.reduction a) C.ceiling
    (fun _ hm => C.bounded _ (lift_entry s.prices s.base.image.reduction a _ hm))

private theorem fixedActive (h : Remaining) (s : Image) (paid : Covers s.prices radixNeed)
    (r : ResourceBounds s.prices s.base) (a : Input) (w : Window)
    (ok : available s.prices s.base.image.reduction a w .dedup) (L : ℕ) (j : Journal a.n) :
    Refines (fixedCert h s paid r a w .dedup ok).exec
      (fun _ : Unit => (packet w (s.prices.handle a) ∗ journalRep s.prices a j) ∗ auxiliary s.prices a)
      (writerReady s.prices a) (readVectors s.prices a)
      (fun _ => costed (charge s.prices a j) (ordered a j.active))
      ((s.prices.window a).unit L) L ((s.prices.window a).env L) := by
  cases ok.2.2
  have act := (realization h paid r a).contract L (fun _ => rfl) (writer_decodes s.prices a)
  exact ⟨fun _ _ => to_frozen_entry (r := s.base.image.reduction),act.unique,
    fun _ => act.represents j,fun _ => act.distribution j,fun _ => act.time j,fun _ => act.prefix j⟩

private structure InstalledRow (s : Image) (txt : Text) where
  certificate : s.CodeCert .radixDedup txt
  active : ∀ a w (ok : available s.prices s.base.image.reduction a w .dedup) L,
    s.limit ≤ L → ∀ j : Journal a.n,
    Refines (certificate a w .dedup ok).exec
      (fun _ : Unit => (packet w (s.prices.handle a) ∗ journalRep s.prices a j) ∗ auxiliary s.prices a)
      (writerReady s.prices a) (readVectors s.prices a)
      (fun _ => costed ((j.rows.length-j.first+1)*s.prices.callback.atInput a) (ordered a j.active))
      ((s.prices.window a).unit L) L ((s.prices.window a).env L)

private theorem text_eq (s : Image) (install : radixCode.Installed s) :
    s.text .radixDedup = fixedText := by
  obtain ⟨hi,hc,hw⟩ := install; simp only [Image.text,hi,hc,hw,radixCode,fixedText]

def radixExportOfRemaining (h : Remaining) : RadixExport where
  code := radixCode
  need := radixNeed
  row s install paid r := by
    have fixed : InstalledRow s fixedText :=
      ⟨fixedCert h s paid r,fun a w ok L _ => fixedActive h s paid r a w ok L⟩
    have ready : InstalledRow s (s.text .radixDedup) := (text_eq s install).symm ▸ fixed
    exact ⟨ready.certificate,ready.active⟩

end LinftySVP.Layered.Enumeration.Impl.Radix
