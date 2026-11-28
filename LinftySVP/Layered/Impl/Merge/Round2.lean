import LinftySVP.Layered.Impl.Merge.Empty
import LinftySVP.Layered.Impl.Merge.Frame
import LinftySVP.Layered.Impl.Merge.Layers
import LinftySVP.Layered.Impl.Merge.Retention
import LinftySVP.Layered.Impl.Merge.Spill
import LinftySVP.Layered.Impl.Merge.Original

/-! C8's unified row for the frozen assembly. Both nonempty guard sites use
the installed C11 program, including its enter, receive and caller restoration. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge
open Algorithm Structured Kit Model
open scoped Classical

private def port (A : Instance) := wireAt A.req A.w (WireRun.encode A) (Original.source A)

private def chosen (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard=Guard.code) (A : Instance)
    {red} (call : A.callable red) (left : A.xs ≠ []) (right : A.ys ≠ []) (m : Memory) (entry : (port A).entry m) :
    WireRun.Path A (code s) m (Original.fuel A) (Original.model A) 0 := by
  have hp : holds (A.req.input A.w) m := entry.choose_spec
  have sz : A.size := hp.choose_spec.1
  have pkt : holds (packet A.w A.req.payload) m := ⟨hp.choose,hp.choose_spec.2⟩
  exact (Original.run s ad guard A call sz (packetData pkt) left right).some

private def nonemptyRow (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard=Guard.code) (A : Instance)
    {red} (call : A.callable red) (left : A.xs ≠ []) (right : A.ys ≠ []) :
    {c : Certificate (code s) (port A) // ReductionSpec red → ∀ L, Contract c A.w L} := by
  let pick := chosen s ad guard A call left right
  let paths (m : Memory) (h : (port A).entry m) := (pick m h).path.exec
  let cert : Certificate (code s) (port A) := {
    exec := Prime.Execution.select (t:=code s) (P:=(port A).entry) paths
    ceiling := Original.fuel A
    bounded := fun st h => (Prime.Execution.select_bound (t:=code s) paths st h).le.trans ((pick _ h).path.bounded st rfl) }
  refine ⟨cert,fun spec L => ?_⟩
  have eqn (st : State) (h : (port A).entry st.mem) : cert.exec.law st=(pick st.mem h).path.exec.law st :=
    Prime.Execution.select_law (t:=code s) paths st h
  refine ⟨fun _ _ h => ⟨(),h⟩,packet_unique _,?_,?_,?_,?_⟩
  · intro _ st F h z hz
    have entry : (port A).entry st.mem := ⟨(),holds_left h⟩
    rw [eqn st entry] at hz
    obtain ⟨f,out⟩ := (pick _ entry).path.after st rfl z hz
    exact replaceSlice h (fun _ hp => packet_domain hp.2) f out.packet
  · intro _ st F h
    have entry : (port A).entry st.mem := ⟨(),holds_left h⟩
    rw [eqn st entry]
    exact (pick _ entry).path.distribution st rfl
  · intro _ st F h live place z hz K cap
    have entry : (port A).entry st.mem := ⟨(),holds_left h⟩
    rw [eqn st entry] at hz
    obtain ⟨j,matchCost,time⟩ := (pick _ entry).paid (Costs.per_report A spec call) L st rfl live place z hz
    rw [Nat.zero_add] at time
    exact time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (cap j matchCost)) _)
  · intro _ prog st F h live placed place cells width hc hw
    have entry : (port A).entry st.mem := ⟨(),holds_left h⟩
    rw [eqn st entry]
    exact (pick _ entry).path.prefix L prog st rfl live placed place cells width hc hw

private def transportCert {a b : Text} {p : Protocol} (e : a=b) (c : Certificate a p) : Certificate b p := e ▸ c

private theorem transportContract {a b : Text} {p : Protocol} (e : a=b) (c : Certificate a p) {w L}
    (h : Contract c w L) : Contract (transportCert e c) w L := by subst b; exact h

private def row (s : Image) (own : Installed s) (ad : Adapters.Installed s) (guard : s.part .guard=Guard.code)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) (a : Input) (w : Window) (q : Request a .merge)
    (hc : s.available r q w) :
    {c : Certificate (code s) (protocol r sm a w q) // ReductionSpec r → ∀ L, Contract c w L} := by
  cases q with
  | merge d j xs ys =>
    by_cases empty : xs=[] ∨ ys=[]
    · let cert := Empty.certificate s own r sm a w d j xs ys empty
      exact ⟨transportCert (text_eq s own) cert,fun _ L => transportContract (text_eq s own) cert (Empty.contract s own r sm a w d j xs ys empty hc L)⟩
    · let A : Instance := ⟨a,w,d,j,xs,ys⟩
      have call : A.callable r := ⟨hc.1.2.1,hc.1.2.2⟩
      exact nonemptyRow s ad guard A call (fun h => empty (.inl h)) (fun h => empty (.inr h))

def localCertificate (s : Image) (own : Installed s) (ad : Adapters.Installed s) (guard : s.part .guard=Guard.code) :
    CodeCert s .merge (code s) := fun r sm a w q hc => (row s own ad guard r sm a w q hc).1

def certificate (s : Image) (own : Installed s) (ad : Adapters.Installed s) (guard : s.part .guard=Guard.code) :
    SlotCert s .merge := Kit.install (text_eq s own) (localCertificate s own ad guard)

end LinftySVP.Layered.Main.Impl.Merge
