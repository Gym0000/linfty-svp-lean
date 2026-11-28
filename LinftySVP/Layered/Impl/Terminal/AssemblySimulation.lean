import LinftySVP.Layered.Impl.Terminal.CompleteSimulation
import LinftySVP.Layered.Impl.Terminal.AssemblyTermination

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Execution
open Algorithm Structured Model Kit Termination ScanPacket Directory Directory.ModelGroups Compose

theorem wire_encoding {n : ℕ} {B : RationalBasis n} (v : SearchResult B) :
    (answerWords (fun _ : Unit => []) (match v.stop with | none => .ok () | some e => .error e))++wordsV v.best.val=encoding v := by
  cases v with
  | mk b stop => cases stop <;> rfl

theorem available_fee {s : Image} {r : Reduction} (x : ScanPacket) (hc : s.available r x.req x.w) :
    (1+x.total)*x.fee ≤ Wcap x.a.n x.a.S := by
  have cap := x.req.listsFit_of_domain r hc.1.2.1
  change x.left.length ≤ Lcap x.a.n ∧ x.right.length ≤ Lcap x.a.n at cap
  simpa only [ScanPacket.total,ScanPacket.fee,Nat.add_assoc] using Bootstrap.first_reservation x.a.n x.a.S x.left.length x.right.length cap.1 cap.2

def charge (x : ScanPacket) := (1+x.total)*x.fee+(ledger x).2

theorem priced_model (x : ScanPacket) (afford : (1+x.total)*x.fee ≤ Wcap x.a.n x.a.S) :
    mapC (fun v : SearchResult x.a.B => answerWords (fun _ : Unit => []) (match v.stop with | none => .ok () | some e => .error e)++wordsV v.best.val)
      (terminalWith x.fee (Wcap x.a.n x.a.S) x.grid x.center x.left x.right x.original) =
        costed (charge x) (encoding (ledger x).1.1) := by
  have agreement := Events.terminal_events x afford
  change terminalWith x.fee (Wcap x.a.n x.a.S) x.grid x.center x.left x.right x.original=costed (charge x) (ledger x).1.1 at agreement
  rw [agreement,map_costed,wire_encoding]

theorem wire_port {cutoff : ℕ} (r : Reduction) (sm : SmallSolution cutoff) (x : ScanPacket) (i : (protocol r sm x.a x.w x.req).In) :
    (protocol r sm x.a x.w x.req).model i =
      mapC (fun v : SearchResult x.a.B => answerWords (fun _ : Unit => []) (match v.stop with | none => .ok () | some e => .error e)++wordsV v.best.val)
        (Model.terminal x.grid x.center x.left x.right x.original) := rfl

theorem selected_model {n : ℕ} {B : RationalBasis n} (d : GridData n) (z : Vec n) (xs ys : List (Vec n)) (b : Candidate B) (fee work : ℕ)
    (cost : overhead n (inputSize B)=fee) (cap : Wcap n (inputSize B)=work) :
    Model.terminal d z xs ys b=terminalWith fee work d z xs ys b := by
  unfold Model.terminal; rw [cost,cap]

theorem selected_fee (x : ScanPacket) : overhead x.a.n (inputSize x.a.B)=x.fee :=
  (ScanPacket.fee.eq_def x).symm

theorem selected_cap (x : ScanPacket) : Wcap x.a.n (inputSize x.a.B)=Wcap x.a.n x.a.S := rfl

theorem packet_model (x : ScanPacket) :
    Model.terminal x.grid x.center x.left x.right x.original =
      terminalWith x.fee (Wcap x.a.n x.a.S) x.grid x.center x.left x.right x.original :=
  @selected_model x.a.n x.a.B x.grid x.center x.left x.right x.original x.fee (Wcap x.a.n x.a.S) (selected_fee x) (selected_cap x)

def portEncoding (x : ScanPacket) (v : SearchResult x.a.B) :=
  answerWords (fun _ : Unit => []) (match v.stop with | none => .ok () | some e => .error e)++wordsV v.best.val

theorem request_model (x : ScanPacket) :
    mapC (portEncoding x) (Model.terminal x.grid x.center x.left x.right x.original) =
    mapC (portEncoding x) (terminalWith x.fee (Wcap x.a.n x.a.S) x.grid x.center x.left x.right x.original) :=
  congrArg (mapC (portEncoding x)) (packet_model x)

theorem port_price {cutoff : ℕ} (r : Reduction) (sm : SmallSolution cutoff) (x : ScanPacket) (i : (protocol r sm x.a x.w x.req).In)
    (afford : (1+x.total)*x.fee ≤ Wcap x.a.n x.a.S) :
    (protocol r sm x.a x.w x.req).model i=costed (charge x) (encoding (ledger x).1.1) := by
  have a := wire_port r sm x i
  change (protocol r sm x.a x.w x.req).model i=mapC (portEncoding x) (Model.terminal x.grid x.center x.left x.right x.original) at a
  have b := request_model x
  exact a.trans (b.trans (priced_model x afford))

theorem priced_run (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code) (cand : s.part .candidate=Candidate.code)
    {r : Reduction} (math : ReductionSpec r) (words : ReportWordsBound r) (x : ScanPacket) (hc : s.available r x.req x.w)
    (ne : Component.HasEntries x.left x.right) (L : ℕ) (st : Algorithm.State) (F : HProp)
    (before : holds (localPre x.w x.a 8 x.req.payload ∗ F) st.mem) (running : st.halted=false) :
    CallSim.SimAt x.w L (code s) st (costed (charge x) (encoding (ledger x).1.1)) (fun y m => holds (Main.packet x.w y ∗ F) m) := by
  obtain ⟨heap,sz,pk⟩ := holds_left before
  obtain ⟨u,k,run,cost,frame,packet⟩ := complete s own ad gd cand math words x hc sz ne (packetData ⟨heap,pk⟩)
  have codeRun : Steps x.w (code s) st.mem u k := (Terminal.text_eq s own) ▸ run
  have returned := replaceSlice before (fun _ pre => packet_domain pre.2) frame packet.packet
  have coupled := Sim.ofSteps (L := L) codeRun st rfl running cost (encoding (ledger x).1.1)
  exact coupled.weaken rfl (fun _ t seen => ⟨t,seen,le_rfl⟩) (fun _ _ _ ⟨hw,hm⟩ => hm.symm ▸ hw.symm ▸ returned)

theorem refines (s : Image) (own : Installed s) (ad : Adapters.Installed s) (gd : s.part .guard=Guard.code) (cand : s.part .candidate=Candidate.code)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) (math : ReductionSpec r) (words : ReportWordsBound r) : Component.NonemptySim s r sm := by
  intro a w grid z xs ys best nonempty hc L _ port input st F before running
  let x : ScanPacket := ⟨a,w,grid,z,xs,ys,best⟩

  have physical := priced_run s own ad gd cand math words x hc nonempty L st F before running
  have eq := port_price r sm x input (available_fee x hc)
  exact (congrArg (fun law : Comp (List ℤ) => CallSim.SimAt x.w L (code s) st law (fun y m => holds (Main.packet x.w y ∗ F) m)) eq).mpr physical

end LinftySVP.Layered.Main.Impl.Terminal.Execution

namespace LinftySVP.Layered.Main.Impl.Terminal
open Assembly

theorem terminalSimInstalled (s : Image) (own : Installed s) (ad : Adapters.Installed s)
    (gd : s.part .guard=Guard.code) (cand : s.part .candidate=Candidate.code) :
    s.ForSpecs fun r sm => GridGeometry r → ReportWordsBound r → s.CallAt r sm .reportBudget → s.CallAt r sm .reportUpdate → Component.NonemptySim s r sm :=
  fun r sm math _ _ words _ _ => Execution.refines s own ad gd cand r sm math words

variable (pc : PendingCode)
local notation "S" => image pc

end LinftySVP.Layered.Main.Impl.Terminal
