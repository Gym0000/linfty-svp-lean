import LinftySVP.Layered.Impl.Preprocess.Prepare
import LinftySVP.Layered.Impl.Preprocess.Finish
import LinftySVP.Layered.Impl.Preprocess.Execution

/-! C5 wrapper around the frozen reduction call, with a uniform selected
termination witness and the same stopped law at every placed limit. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Preprocess

open Algorithm Structured Model Kit Compose
open scoped Classical

structure Installed (s : Image) : Prop where
  basis : s.part .checkBasis = checkBasis
  stage : s.prepare .reduction = prepare
  consume : s.receive .reduction = receive
  radius : s.part .checkRadius = checkRadius

def invokeReduction (s : Image) : Text :=
  .seq prepare (.seq (s.call .reduction (s.part .reduceBasis)) receive)

def code (s : Image) : Text :=
  .seq checkBasis (.seq (Image.whenLive (invokeReduction s)) checkRadius)

theorem installed_text (s : Image) (h : Installed s) : s.text .preprocess = code s := by
  simp only [Image.text,Image.preprocessText,Image.invoke,code,invokeReduction,h.basis,h.stage,h.consume,h.radius]

namespace Call
variable (x : Call)

abbrev port (r : Reduction) {N} (sm : SmallSolution N) := protocol r sm x.a x.w x.request

private abbrev callPort (r : Reduction) {N} (sm : SmallSolution N) : Protocol :=
  ⟨Unit,RationalBasis x.a.n,fun _ => x.workPre r sm,x.workPost r sm,(x.childPort r sm).decode,
    fun _ => (costed enterOps ()).bind fun _ =>
      ((x.childPort r sm).model ()).bind fun A => costed leaveOps A⟩

private def callOps (r : Reduction) := enterOps+r.cost x.g.basis+leaveOps

private theorem call_model (r : Reduction) {N} (sm : SmallSolution N) :
    (x.callPort r sm).model () = costed (x.callOps r) (r.select x.g.basis) := by
  simp only [callPort,callOps,Call.childPort,protocol,costed,Comp.pay_pure_bind,Comp.pay_pay,Nat.add_assoc]

private def childComponent (s : Image) (r : Reduction) (sm : SmallSolution s.cutoff.value)
    (call : s.CallAt r sm .reduction) (hc : s.available r x.request x.w)
    (fits : x.Fits) (L : ℕ) (hL : s.limit ≤ L) :
    Component (s.call .reduction (s.part .reduceBasis)) (x.callPort r sm) x.w L := by
  have fit : x.saved.length+1 ≤ Site.spill x.request*page x.a.n x.a.S := by
    change 2 ≤ 1*page x.a.n x.a.S
    simpa only [Nat.one_mul] using x.savedFits
  exact Classical.choice
    ((call x.a x.w x.request x.childRequest hc fits trivial (x.child_domain hc.1.2.1)
      (x.basis_bound hc.1) (by intro h; cases h) x.saved fit L hL).2 ())

def basisFuel := 7*x.a.n+22
def stageFuel := 20*x.a.S+5*x.a.n+11100+8*x.matrixLen
def receiveFuel := 8*x.matrixLen+13

private theorem fees (r : Reduction) :
    x.basisFuel+(1+(x.stageFuel+(x.callOps r+x.receiveFuel)))+radiusFuel x ≤
      r.cost x.g.basis+overhead x.a.n x.a.S := by
  let n := x.a.n
  let S := x.a.S
  let X := n+S+1
  have p : 1 ≤ X := by dsimp [X]; omega
  have hn : n ≤ X := by dsimp [X]; omega
  have hs : S ≤ X := by dsimp [X]; omega
  have hsq : n*n ≤ X*X := Nat.mul_le_mul hn hn
  have sq : X*X ≤ X^128 := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right p (by decide)
  have linear : X ≤ X^128 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ X^128 := Nat.one_le_pow _ _ p
  have huge : 10^5 * X^128 ≤ 10^60 * X^128 :=
    Nat.mul_le_mul_right _ (by decide)
  change _ ≤ r.cost x.g.basis + 10^60 * X^128
  unfold basisFuel stageFuel receiveFuel radiusFuel callOps enterOps leaveOps matrixLen
  change 7*n+22+(1+(20*S+5*n+11100+8*(2*n*n+1)+
    (1+r.cost x.g.basis+12+(8*(2*n*n+1)+13))))+
      ((18*n+16)*n+60+8*(1+n+(2*n*n+1))) ≤ _
  have h : (18*n+16)*n = 18*(n*n)+16*n := by ring
  rw [h,show 2*n*n=2*(n*n) by ring]
  omega

private def checked (F : HProp) (m : Memory) : Prop :=
  holds (x.request.input x.w ∗ F) m ∧ HeaderData x m ∧
    0 < m 3 ∧ bits (m 3) ≤ (x.w.env 0).width

private def received (A : RationalBasis x.a.n) (F : HProp) (m : Memory) : Prop :=
  holds (packet x.w (x.withMatrix A) ∗ F) m ∧ Received x A m

private theorem framed_basis {r : Reduction} (hc : callable r x.request x.w)
    {m : Memory} {F : HProp} (h : holds (x.request.input x.w ∗ F) m) (fits : x.Fits) :
    ∃ u k, Steps x.w checkBasis m u k ∧ k ≤ x.basisFuel ∧ x.checked F u := by
  obtain ⟨d,_,rep⟩ := holds_left h
  have packet := packetData (show holds (packet x.w x.request.payload) m from ⟨d,rep⟩)
  obtain ⟨u,k,step,cap,keep,head,live,width⟩ := checkBasis_run x hc packet fits
  refine ⟨u,k,step,cap,?_,head,live,width⟩
  exact replaceSlice h (fun _ p => packet_domain p.2) (keep.mono (scan_owned _))
    ⟨fits,(packet_scan packet keep).packet⟩

private theorem framed_prepare {r : Reduction} (hc : callable r x.request x.w)
    {N} (sm : SmallSolution N) {m : Memory} {F : HProp} (h : x.checked F m) (fits : x.Fits) :
    ∃ u k, Steps x.w prepare m u k ∧ k ≤ x.stageFuel ∧ holds (x.workPre r sm ∗ (x.spare ∗ F)) u := by
  obtain ⟨d,_,rep⟩ := holds_left h.1
  have packet := packetData (show holds (packet x.w x.request.payload) m from ⟨d,rep⟩)
  obtain ⟨u,k,step,cap,same,stage⟩ := prepare_run x hc packet h.2.1 fits
  exact ⟨u,k,step,cap,x.transport_frame r sm fits stage h.1 same⟩

private theorem framed_receive {r : Reduction} (spec : ReductionSpec r) (hc : callable r x.request x.w)
    {N} (sm : SmallSolution N) {m : Memory} {F : HProp}
    (h : holds (x.workPost r sm (r.select x.g.basis) ∗ (x.spare ∗ F)) m) (fits : x.Fits) :
    ∃ u k, Steps x.w receive m u k ∧ k ≤ x.receiveFuel ∧ x.received (r.select x.g.basis) F u := by
  obtain ⟨u,k,step,cap,same,ret⟩ := receive_run x spec hc (x.readback r sm (holds_left h)) fits
  have h' := h
  rw [← sep_assoc] at h'
  exact ⟨u,k,step,cap,replaceSlice h' (fun _ hp => x.resumed_domain r sm _ fits hp) same ret.packet.packet,ret⟩

private theorem framed_radius {r : Reduction} (spec : ReductionSpec r) (hc : callable r x.request x.w)
    {m : Memory} {F : HProp} (h : x.received (r.select x.g.basis) F m) (fits : x.Fits) :
    ∃ u k, Steps x.w checkRadius m u k ∧ k ≤ radiusFuel x ∧
      holds (packet x.w (answer x.ell x.g (r.select x.g.basis)) ∗ F) u := by
  obtain ⟨u,k,step,cap,same,out⟩ := checkRadius_run x spec hc fits h.2
  exact ⟨u,k,step,cap,replaceSlice h.1 (fun _ hp => packet_domain hp) same out.packet⟩

private theorem bound_call (s : Image) {r : Reduction} {sm : SmallSolution s.cutoff.value}
    {L : ℕ} (c : Component (s.call .reduction (s.part .reduceBasis)) (x.callPort r sm) x.w L)
    {t : State} {F : HProp} (h : holds (x.workPre r sm ∗ (x.spare ∗ F)) t.mem)
    (live : t.halted = false) :
    Bounded (s.call .reduction (s.part .reduceBasis)) t c.certificate.ceiling
      (fun m => holds (x.workPost r sm (r.select x.g.basis) ∗ (x.spare ∗ F)) m) := by
  have entry := c.refines.valid () _ (holds_left h)
  refine ⟨_,(StopsWithin.ofReturning c.certificate.exec t entry live).mono
    (c.certificate.bounded t entry),?_⟩
  intro z hz
  have supported := c.refines.supported () t (x.spare ∗ F) h z hz
  rw [x.call_model r sm,costed_value,PMF.mem_support_pure_iff] at supported
  exact supported ▸ c.refines.represents () t (x.spare ∗ F) h z hz

private theorem bounded (s : Image) {r : Reduction} {sm : SmallSolution s.cutoff.value}
    (spec : ReductionSpec r) (hc : s.available r x.request x.w) (fits : x.Fits)
    {L : ℕ} (c : Component (s.call .reduction (s.part .reduceBasis)) (x.callPort r sm) x.w L)
    (t : State) (h : holds (x.request.input x.w) t.mem) (live : t.halted = false) :
    Bounded (code s) t (x.basisFuel+((1+(x.stageFuel+(c.certificate.ceiling+x.receiveFuel)))+radiusFuel x))
      (fun m => holds (packet x.w (answer x.ell x.g (r.select x.g.basis))) m) := by
  have hf : holds (x.request.input x.w ∗ emp) t.mem := by simpa only [sep_emp] using h
  obtain ⟨u,k,path,cap,out⟩ := x.framed_basis hc.1 hf fits
  apply Bounded.seq (Bounded.steps path live cap out)
  intro v running checked
  apply Bounded.seq (Bounded.whenLive running checked.2.2.1 ?_)
  · intro z zl hz
    obtain ⟨m,j,path,cap,post⟩ := x.framed_radius spec hc.1 (F := emp) hz fits
    exact Bounded.steps path zl cap (by simpa only [sep_emp] using post)
  · intro b same alive
    obtain ⟨p,j,prep,pcost,pout⟩ := x.framed_prepare hc.1 sm (same ▸ checked) fits
    apply Bounded.seq (Bounded.steps prep alive pcost pout)
    intro z zl staged
    apply Bounded.seq (x.bound_call s c staged zl)
    intro u ul returned
    obtain ⟨v,k,path,cap,post⟩ := x.framed_receive spec hc.1 sm (F := emp) returned fits
    exact Bounded.steps path ul cap post

private theorem simulation (s : Image) {r : Reduction} {sm : SmallSolution s.cutoff.value}
    (spec : ReductionSpec r) (hc : s.available r x.request x.w) (fits : x.Fits)
    {L : ℕ} (c : Component (s.call .reduction (s.part .reduceBasis)) (x.callPort r sm) x.w L)
    (t : State) (F : HProp) (h : holds (x.request.input x.w ∗ F) t.mem) (live : t.halted = false) :
    Sim ctl (x.w.unit L) L (x.w.env L) (lowered (code s)) t ((x.port r sm).model ())
      (fun y m => holds (packet x.w y ∗ F) m) := by
  let A := r.select x.g.basis
  let result := answer x.ell x.g A
  let subModel := (costed x.stageFuel ()).bind fun _ =>
    (costed (x.callOps r) A).bind fun _ => costed x.receiveFuel ()
  let model := (costed x.basisFuel ()).bind fun _ =>
    (Comp.pay 1 subModel).bind fun _ => costed (radiusFuel x) result
  have sub : ∀ st : State, st.halted = false → x.checked F st.mem →
      Sim ctl (x.w.unit L) L (x.w.env L) (lowered (invokeReduction s)) st subModel
        (fun _ m => x.received A F m) := by
    intro st live start
    obtain ⟨u,k,prep,kb,out⟩ := x.framed_prepare hc.1 sm start fits
    apply Sim.bind (simSteps (out := fun _ m => holds (x.workPre r sm ∗ (x.spare ∗ F)) m)
      prep live kb (value := ()) out)
    rintro ⟨⟩ childStart _ childLive _ staged
    have sim := Sim.ofRefines c.refines () childStart (x.spare ∗ F) staged childLive
    rw [x.call_model r sm] at sim
    apply Sim.bind sim
    intro B ret hB retLive _ fr
    rw [costed_value,PMF.mem_support_pure_iff] at hB
    subst B
    obtain ⟨u,k,path,cap,post⟩ := x.framed_receive spec hc.1 sm fr fits
    exact simSteps path retLive cap post
  have joined : Sim ctl (x.w.unit L) L (x.w.env L) (lowered (code s)) t model
      (fun y m => holds (packet x.w y ∗ F) m) := by
    obtain ⟨u,k,head,kb,out⟩ := x.framed_basis hc.1 h fits
    apply Sim.bind (simSteps (out := fun _ m => x.checked F m) head live kb (value := ()) out)
    rintro ⟨⟩ callStart _ callLive _ chk
    have size := (x.space fits).1
    have reg : ctl < x.w.hi := by change 256 < x.w.hi; have := x.w.above; omega
    have branch := Sim.ifTrue (r := (3 : Fin 256)) (z := .skip) callLive chk.2.2.1 reg chk.2.2.2
      (fun u hu ul _ => sub u ul (hu ▸ chk))
    apply Sim.bind branch
    rintro ⟨⟩ finish _ alive _ received
    obtain ⟨u,k,path,cap,post⟩ := x.framed_radius spec hc.1 received fits
    exact simSteps path alive cap post
  have target : (x.port r sm).model () = costed (r.cost x.g.basis+overhead x.a.n x.a.S) result :=
    model_ok r x.ell x.g (valid_of_reachable hc.1.2.1.2)
  rw [target]
  have fee : model = costed (x.basisFuel+(1+(x.stageFuel+(x.callOps r+x.receiveFuel)))+radiusFuel x) result := by
    simp [model,subModel,costed,Nat.add_assoc]
  rw [fee] at joined
  exact joined.weaken (by simp only [costed_value]) (fun y j hj => by
    rw [costed,Comp.dist_pay_pure,PMF.mem_support_pure_iff] at hj
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hj
    exact ⟨_,by simp [costed],x.fees r⟩) (fun _ _ _ h => h)

private def chosenCertificate (s : Image) (base : SelectedChild s)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) (hc : s.available r x.request x.w) :
    {c : Certificate (code s) (x.port r sm) //
      ∀ L, s.limit ≤ L → ReductionSpec r → s.CallAt r sm .reduction → Contract c x.w L} := by
  classical
  by_cases fit : x.Fits
  · have baseAvailable : s.available s.reduction x.request x.w := hc
    let child := x.childComponent s s.reduction s.smallSolver base.call baseAvailable fit s.limit le_rfl
    let fuel := x.basisFuel+((1+(x.stageFuel+(child.certificate.ceiling+x.receiveFuel)))+radiusFuel x)
    have halt : Halts ctl (lowered (code s)) (x.port r sm).entry fuel := by
      rintro st ⟨⟨⟩,h⟩ live
      obtain ⟨law,stopped,_⟩ := x.bounded s base.spec baseAvailable fit child st h live
      exact ⟨law,stopped⟩
    refine ⟨⟨canon halt,fuel,fun _ _ => le_rfl⟩,?_⟩
    intro L hL spec call
    exact Sim.toRefines halt (fun i _ h => ⟨i,h⟩) (packet_unique x.w)
      (fun ⟨⟩ t F h live => x.simulation s spec hc fit (x.childComponent s r sm call hc fit L hL) t F h live)
  · have halt : Halts ctl (lowered (code s)) (x.port r sm).entry 0 := by
      rintro _ ⟨⟨⟩,d,room,_⟩ _
      exact (fit room).elim
    refine ⟨⟨canon halt,0,fun _ _ => le_rfl⟩,?_⟩
    intro L hL spec call
    apply Sim.toRefines halt (fun i _ h => ⟨i,h⟩) (packet_unique x.w)
    rintro ⟨⟩ t F h _
    obtain ⟨d,room,_⟩ := holds_left h
    exact (fit room).elim

end Call

def localCertificate (s : Image) (base : SelectedChild s) : CodeCert s .preprocess (code s) := by
  intro r sm a w q hc
  cases q with
  | preprocess ell g =>
    let x : Call := ⟨a,w,ell,g⟩
    exact (x.chosenCertificate s base r sm hc).1

def certificate (s : Image) (own : Installed s) (base : SelectedChild s) : SlotCert s .preprocess :=
  install (installed_text s own) (localCertificate s base)

end LinftySVP.Layered.Main.Impl.Preprocess
