import LinftySVP.Layered.Impl.Leaf.Returning
import LinftySVP.Layered.Impl.Leaf.OutputCharge

/-! The frozen leaf slot is represented by one returning law over its
protocol entry. The per-output charge is stated separately from fuel. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Certificate

open Algorithm Structured Model Kit Workspace

private abbrev port {a : Input} (w : Window) (d : GridData a.n) (c : Vec a.n) :=
  wireAt (Request.leaf d c) w (answerWords listWords) (leaf a.S d c)

private def getEntry {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n} {m : Memory}
    (entry : (port w d c).entry m) :
    {x : Workspace.View a w d c // PacketData w x.req.payload m} := by
  have h : holds (localPre w a 5 (Request.leaf d c : Request a .leaf).payload) m := entry.choose_spec
  have fit := h.choose_spec.1
  exact ⟨⟨fit⟩,packetData ⟨h.choose,h.choose_spec.2⟩⟩

private def execute (s : Image) (installed : Returning.Installed s) {r : Reduction}
    {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}
    (avail : s.available r (Request.leaf d c) w)
    (m : Memory) (entry : (port w d c).entry m) :
    Prime.Execution w (Returning.code s) m (Returning.bound d) ((port w d c).model ()).value
      (readPacket w) (fun u => SameOutside (footprint w) m u ∧ PacketData w (readPacket w u) u) :=
  let x := getEntry entry
  Returning.execute s installed x.1 x.2 avail.1.2.1 avail.1.2.2

private def onLeaf (s : Image) (installed : Returning.Installed s) {r : Reduction}
    {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}
    (avail : s.available r (Request.leaf d c) w) :
    Main.Certificate (Returning.code s) (port w d c) where
  exec := Prime.Execution.select (fun m hm => (execute s installed avail m hm).exec)
  ceiling := Returning.bound d
  bounded st hs := by
    rw [Prime.Execution.select_bound _ st hs]
    exact (execute s installed avail st.mem hs).bounded st rfl

private theorem onLeaf_law (s : Image) (installed : Returning.Installed s) {r : Reduction}
    {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}
    (avail : s.available r (Request.leaf d c) w) (st : State) (entry : (port w d c).entry st.mem) :
    (onLeaf s installed avail).exec.law st = (execute s installed avail st.mem entry).exec.law st := by
  exact Prime.Execution.select_law (t := Returning.code s) (P := (port w d c).entry)
    (fun m h => (execute s installed avail m h).exec) st entry

def localCertificate (s : Image) (installed : Returning.Installed s) : CodeCert s .leaf (Returning.code s) :=
  fun r sm a w q avail => by
    cases q with
    | leaf d c => exact onLeaf s installed avail

def certificate (s : Image) (installed : Returning.Installed s) : SlotCert s .leaf :=
  Kit.install (Returning.installed_text s installed) (localCertificate s installed)

/-- A proof of this inequality for the actual execution suffices for the
last field of its contract. It concerns the decoded output's charge. -/
def Pays {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n} (s : Image)
    (installed : Returning.Installed s) {r : Reduction}
    (avail : s.available r (Request.leaf d c) w) : Prop :=
  ∀ L, s.limit ≤ L → ∀ st, (port w d c).entry st.mem → st.halted = false →
    st.pc+(lowered (Returning.code s)).size ≤ L →
    ∀ u ∈ ((onLeaf s installed avail).exec.law st).support, ∀ K,
      (∀ k, (readPacket w u.2.mem,k) ∈ ((port w d c).model ()).dist.support → k ≤ K) →
      u.2.time ≤ st.time+w.unit L*K

theorem pays_of_cost (s : Image) (installed : Returning.Installed s) {r : Reduction}
    {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}
    {avail : s.available r (Request.leaf d c) w}
    (cost : ∀ L, s.limit ≤ L → ∀ st, (port w d c).entry st.mem → st.halted = false →
      st.pc+(lowered (Returning.code s)).size ≤ L →
      ∀ u ∈ ((onLeaf s installed avail).exec.law st).support,
        u.2.time ≤ st.time+w.unit L*(3+(⌈proposals d⌉₊-1)*overhead a.n a.S)) :
    Pays s installed avail := by
  intro L placed st entry live atPc u hu K maxFee
  have same : (onLeaf s installed avail).exec.law st = (execute s installed avail st.mem entry).exec.law st :=
    onLeaf_law s installed avail st entry
  have h : readPacket w u.2.mem ∈ ((port w d c).model ()).value.support := by
    rw [← (execute s installed avail st.mem entry).distribution st rfl,← same]
    exact (PMF.mem_support_map_iff ..).mpr ⟨u,hu,rfl⟩
  obtain ⟨k,hk,bound⟩ := OutputCharge.wire_witness avail.1.2.1 h
  exact (cost L placed st entry live atPc u hu).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (bound.trans (maxFee k hk))) _)

theorem local_refines (s : Image) (installed : Returning.Installed s) {r : Reduction}
    {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}
    {avail : s.available r (Request.leaf d c) w} (fee : Pays s installed avail)
    (L : ℕ) (placed : s.limit ≤ L) : Contract (onLeaf s installed avail) w L := by
  let p := port w d c
  have move (st : State) (h : p.entry st.mem) :
      (onLeaf s installed avail).exec.law st = (execute s installed avail st.mem h).exec.law st :=
    onLeaf_law s installed avail st h
  refine ⟨fun u _ h => ⟨u,h⟩,packet_unique w,?_,?_,?_,?_⟩
  · intro i st F frame z hz
    cases i
    have entry : p.entry st.mem := ⟨(),holds_left frame⟩
    rw [move st entry] at hz
    obtain ⟨keep,out⟩ := (execute s installed avail st.mem entry).after st rfl z hz
    exact replaceSlice frame (fun h hp => packet_domain hp.2) keep out.packet
  · intro i st F frame
    cases i
    have entry : p.entry st.mem := ⟨(),holds_left frame⟩
    rw [move st entry]
    exact (execute s installed avail st.mem entry).distribution st rfl
  · intro i st F frame
    cases i
    exact fee L placed st ⟨(),holds_left frame⟩
  · intro i prog st F frame live atPC fit cells width hc hw
    cases i
    have entry : p.entry st.mem := ⟨(),holds_left frame⟩
    rw [move st entry]
    exact (execute s installed avail st.mem entry).prefix L prog st rfl live atPC fit cells width hc hw

end LinftySVP.Layered.Main.Impl.Leaf.Certificate
