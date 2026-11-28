import LinftySVP.Layered.Impl.Grid.Original

/-! Installation of the bounded stopping certificate into the single Grid
slot. The frame, value law and prefix refer to that certificate itself.
The uniform time bound below uses its physical stopping ceiling. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Grid
open Algorithm Structured Model Kit
open scoped Classical

structure Row (r : Reduction) (p : Protocol) (w : Window) where
  cert : Certificate code p
  unique : ∀ y m, holds (p.post y) m → p.decode m=y
  represented : ∀ x s F, holds (p.pre x ∗ F) s.mem → ∀ z ∈ (cert.exec.law s).support,
    holds (p.post (p.decode z.2.mem) ∗ F) z.2.mem
  distribution : ReductionSpec r → ∀ x s F, holds (p.pre x ∗ F) s.mem →
    (cert.exec.law s).map (fun z => p.decode z.2.mem)=(p.model x).value
  prefixes : ∀ x L, FragmentPrefix cert.exec (p.pre x) L (w.env L)
  time_ceiling : ∀ L s, p.entry s.mem → s.halted=false → s.pc+(lowered code).size ≤ L →
    ∀ z ∈ (cert.exec.law s).support, z.2.time ≤ s.time+w.unit L*cert.ceiling

private def fromCall {r a} (j : Call r a) (w : Window) : Row r (j.port w) w where
  cert := Original.certificate j w
  unique := packet_unique w
  represented := by
    intro x s F hp z hz
    cases x
    exact Original.represented j w s F hp hz
  distribution := by
    intro spec x s F hp
    cases x
    exact Original.distribution j w (@spec) s ⟨(),holds_left hp⟩
  prefixes := by intro x L; cases x; exact Original.prefixes j w L
  time_ceiling := fun L _ hm live place _ hz => Original.time_ceiling j w L hm live place hz

private theorem exists_row (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value)
    (a : Input) (w : Window) (q : Request a .grid) (hc : s.available r q w) :
    Nonempty (Row r (protocol r sm a w q) w) := by
  cases q with
  | root g ell =>
    have reached : ell ∈ scaleGrid a.B a.valid.1 ∧ ReducedAt r a ell g := hc.1.2.1
    have width : WordBound a (Layout.payload a.B .root (rootData a.B g ell)) := by
      rw [← Layout.root_payload]; exact hc.1.2.2
    rw [Call.root_port w sm g ell reached.1 reached.2 width]
    exact ⟨fromCall _ w⟩
  | shift d =>
    obtain ⟨ell,he,g,hg,rfl⟩ := active_data hc.1.2.1
    have width : WordBound a (Layout.payload a.B .shift (rootData a.B g ell)) := by
      rw [← Layout.shift_payload]; exact hc.1.2.2
    rw [Call.shift_port w sm g ell he hg width]
    exact ⟨fromCall _ w⟩

def evidence (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value)
    (a : Input) (w : Window) (q : Request a .grid) (hc : s.available r q w) : Row r (protocol r sm a w q) w :=
  Classical.choice (exists_row s r sm a w q hc)

def localCertificate (s : Image) : CodeCert s .grid code :=
  fun r sm a w q hc => (evidence s r sm a w q hc).cert

def certificate (s : Image) (part : s.part .grid=code) : SlotCert s .grid := install part (localCertificate s)

end LinftySVP.Layered.Main.Impl.Grid
