import LinftySVP.Layered.Impl.Gamma.Drive
import LinftySVP.Layered.Impl.Gamma.Selected
import LinftySVP.Layered.Proofs.Gamma

/-! The C4 row and its same-run refinement at the frozen Gamma port. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Gamma
open Algorithm Structured Model Kit Constructors Resources ResourceRulesReturning
open scoped Classical

def code : Text := .seq Call.sampledText Success.branch

namespace Call

def branchFuel (c : Call) := max (Success.fuel c.a c.p) 10
def output (c : Call) (m : Memory) := ModelLaw.packet c.a.B c.p (m 239)
def branchBill (c : Call) (m : Memory) (L : ℕ) :=
  c.w.unit L*(if 0 < m 239 then overhead c.a.n c.a.S else 10)

private theorem draw_input (c : Call) :
    (c.sampler.m,c.sampler.r) = (c.p^c.a.n-1,attempts c.a.n (inputSize c.a.B)) := rfl

theorem draw_support (c : Call) {m : Memory} (h : c.Drawn m) :
    m 239 ∈ (Pilot.CoordinateDraw.model (c.p^c.a.n-1,attempts c.a.n (inputSize c.a.B))).value.support :=
  ModelLaw.support_transport (c.draw_input) h.value

theorem port_joint (c : Call) :
    c.port.model () = c.drawModel.bind (ModelLaw.continuation c.a.B c.p) :=
  (ModelLaw.joint c.a.B c.p).trans
    (congrArg (fun input => (Pilot.CoordinateDraw.model input).bind (ModelLaw.continuation c.a.B c.p))
      c.draw_input.symm)

structure Finished (c : Call) (m u : Memory) : Prop where
  packet : PacketData c.w (c.output m) u
  frame : SameOutside (footprint c.w) m u

theorem branch_paths (c : Call) (bound : GammaWordsBound) :
    Trace.Paths c.w Success.branch c.Drawn c.branchFuel c.Finished c.branchBill := by
  intro s h
  have enough := scratch_fits h.fits
  have above := c.w.above
  have room : 256 < c.w.hi := by unfold scratchStart at enough; omega
  have sampled := c.draw_support h
  have range := tag_range c.positive sampled
  have xb : (s.mem 239).natAbs ≤ c.p^c.a.n := by omega
  have narrow := (Nat.size_le_size xb).trans (Preparation.power_width c.a c.modulusWidth)
  have word : bits (s.mem 239) ≤ (c.w.env 0).width := narrow.trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans (Preparation.width_fits c.a h.fits.2))
  by_cases pos : 0 < s.mem 239
  · obtain ⟨ell,scale,hp⟩ := c.reachable
    obtain ⟨m,k,g,success,count,frame,tag,packet⟩ := Success.success_run bound scale hp c.modulus
      h.fits.2 c.modulusWidth (by omega) h.ready rfl pos sampled
    have gas : 1+k ≤ Success.fuel c.a c.p := by omega
    have path := Steps.ifTrue (r := (239 : Fin 256)) (b := block timeoutOps) pos room word success
    have rep : PacketData c.w (c.output s.mem) m := by
      change PacketData c.w (answerWords gammaWords (finish c.a.B c.p (s.mem 239))) m
      rw [tag]
      exact packet
    obtain ⟨z,hz⟩ := Trace.ofSteps rfl path (gas.trans (le_max_left ..))
      (show c.Finished s.mem m from ⟨rep,frame⟩)
    refine ⟨z,hz.weaken ?_⟩
    intro L
    unfold branchBill
    rw [ite_eq_left pos]
    exact Nat.mul_le_mul_left _ (gas.trans (Success.fuel_le c.a (prime_bits c.a scale hp)))
  · have len : 0 < (inputWords c.a.B c.p).length := by rw [input_length]; omega
    obtain ⟨err,frame,packet⟩ := timeout_run h.ready.packet len
    have path := Steps.ifFalse (r := (239 : Fin 256)) (a := Success.code) pos room word err
    have fp : ctl ∈ footprint c.w := Finset.mem_union_left _ (by decide)
    have wp : ctl ∈ Preparation.workBank := by decide
    let v := evalBlock timeoutOps s.mem
    have put := (SameOutside.refl Preparation.workBank v).update wp 1
    have eq : c.output s.mem = [-3] := by simp [output,ModelLaw.packet,finish,pos,answerWords]; rfl
    obtain ⟨z,hz⟩ := Trace.ofSteps rfl path (le_max_right (Success.fuel c.a c.p) 10)
      (show c.Finished s.mem _ from ⟨eq ▸ Preparation.packet_keep packet put,frame.update fp 1⟩)
    exact ⟨z,hz.weaken (fun L => by simp [branchBill,pos])⟩

def tail (c : Call) (bound : GammaWordsBound) := Trace.Paths.execution (c.branch_paths bound)

def execution (c : Call) (bound : GammaWordsBound) : Returning ctl (lowered code) c.port.entry :=
  c.sampled.seq (c.tail bound) (fun _ h _ hz => (c.sampled_state h hz).1)
    (fun _ => c.branchFuel) (fun _ h _ hz =>
      Trace.Paths.bound (c.branch_paths bound) _ (c.sampled_state h hz).1)

def certificate (c : Call) (bound : GammaWordsBound) : Certificate code c.port :=
  ⟨c.execution bound,c.prepFuel+Pilot.CoordinateDraw.ops c.sampler.m c.sampler.r+c.branchFuel,
    fun s hs => Nat.add_le_add_right (c.sampled_bound s hs) _⟩

private theorem observe_tail (c : Call) (bound : GammaWordsBound) {s : State} (h : c.Drawn s.mem)
    {z : ℕ × State} (hz : z ∈ ((c.tail bound).law s).support) :
    Trace.Result c.w Success.branch s c.branchFuel (c.Finished s.mem) (c.branchBill s.mem) z :=
  Trace.Paths.observed (c.branch_paths bound) h hz

theorem decode_tail (c : Call) (bound : GammaWordsBound) {s : State} (h : c.Drawn s.mem)
    {z : ℕ × State} (hz : z ∈ ((c.tail bound).law s).support) :
    c.port.decode z.2.mem = c.output s.mem := by
  have post := (c.observe_tail bound h hz).returned
  exact packet_unique _ _ _ ⟨footprint c.w,post.packet.packet⟩

theorem law (c : Call) (bound : GammaWordsBound) {s : State} (h : c.port.entry s.mem) :
    ((c.execution bound).law s).map (fun z => c.port.decode z.2.mem) = (c.port.model ()).value := by
  change ((c.sampled.law s).bind fun x => ((c.tail bound).law x.2).map
    (fun y => (x.1+y.1,y.2))).map (fun z => readPacket c.w z.2.mem) = (c.port.model ()).value
  apply Eq.trans ?_ (congrArg (fun x : Comp (List ℤ) => x.value) c.port_joint).symm
  rw [Comp.value_bind,← c.sampled_law h,PMF.bind_map,PMF.map_bind]
  apply bind_congr_support
  intro x hx
  simp only [PMF.map_comp,Function.comp_def,ModelLaw.continuation,costed,
    Comp.value_pay,Comp.value_pure]
  have opts : ∀ y ∈ ((c.tail bound).law x.2).support, readPacket c.w y.2.mem = c.output x.2.mem :=
    fun _ hy => c.decode_tail bound (c.sampled_state h hx).1 hy
  change ((c.tail bound).law x.2).map (fun y => readPacket c.w y.2.mem) = PMF.pure (c.output x.2.mem)
  rw [PMF.map,← PMF.bind_const ((c.tail bound).law x.2) (PMF.pure (c.output x.2.mem))]
  apply bind_congr_support
  intro y hy
  exact congrArg PMF.pure (opts y hy)

theorem time (c : Call) (bound : GammaWordsBound) {s : State} (h : c.port.entry s.mem)
    (live : s.halted = false) (L : ℕ) (place : s.pc+(lowered code).size ≤ L)
    {z : ℕ × State} (hz : z ∈ ((c.execution bound).law s).support) (K : ℕ)
    (allow : ∀ j, (c.port.decode z.2.mem,j) ∈ (c.port.model ()).dist.support → j ≤ K) :
    z.2.time ≤ s.time+c.w.unit L*K := by
  obtain ⟨x,hx,next⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp next
  have mid := (c.sampled_state h hx).1
  have rs := c.observe_tail bound mid hy
  let z := x.2.mem 239
  let f := ModelLaw.continuation c.a.B c.p
  have out : c.output x.2.mem ∈ (f z).value.support := by simp [f,z,output,ModelLaw.continuation,costed]
  have budget : ∀ j, (c.output x.2.mem,j) ∈ (c.drawModel.bind f).dist.support → j ≤ K := by
    intro j hj
    apply allow j
    rw [c.decode_tail bound mid hy]
    rw [c.port_joint]
    exact hj
  obtain ⟨i,j,paid,stepCost,total⟩ := Comp.bind_output_costs c.drawModel f (a := z) mid.value out budget
  have hfee : ModelLaw.charge c.a.B c.p z ≤ j := by
    apply stepCost
    simp [f,ModelLaw.continuation,costed,output,z]
  have hf := ModelLaw.charge_of_support c.positive (c.draw_support mid)
  have firstCost := c.sampled_time h live L (by
    change s.pc+((lowered Call.sampledText).size+(lowered Success.branch).size) ≤ L at place
    omega) hx i paid
  have pc := c.sampled.return_pc s h x hx
  let prog := List.replicate x.2.pc (.halt : Instr) ++ fragment ctl (lowered Success.branch) x.2.pc
  have atPc : At prog x.2.pc (fragment ctl (lowered Success.branch) x.2.pc) := by
    simpa [prog] using (At.self prog).right
  have lastCost := (rs.placed prog (c.sampled.running s h live x hx) atPc L (by
    change s.pc+((lowered Call.sampledText).size+(lowered Success.branch).size) ≤ L at place
    omega)).2.2
  have positive : 0 < c.sampler.r := Implementation.ClosureThreshold.attempts_pos ..
  have minI : 25 ≤ i := ModelLaw.draw_fee_of_bound positive mid.value paid
  have cells : 257 ≤ c.w.hi := by
    have far := scratch_fits mid.fits
    have base := c.w.above
    unfold scratchStart at far
    omega
  have lowPrice := Billing.sampler_fee c.a mid.fits.2 c.positive c.modulusWidth cells L
  let U := c.w.unit L
  have discount : 18*U+c.sampler.unit L*i ≤ U*i := by
    have aa : 72 ≤ 3*i := by omega
    have lift := Nat.mul_le_mul_right U aa
    have hsum : 4*(18*U+c.sampler.unit L*i) ≤ 4*(U*i) := calc
      _ = 72*U+(4*c.sampler.unit L)*i := by ring
      _ ≤ (3*i)*U+U*i := Nat.add_le_add lift (Nat.mul_le_mul_right i lowPrice)
      _ = 4*(U*i) := by ring
    omega
  have branch : c.branchBill x.2.mem L ≤ 10*U+U*j := by
    change U*(if 0 < z then overhead c.a.n c.a.S else 10) ≤ _
    by_cases positive : 0 < z
    · have spec : ModelLaw.charge c.a.B c.p z = if 0 < z then overhead c.a.n c.a.S else 0 := hf
      rw [spec,ite_eq_left positive] at hfee
      rw [ite_eq_left positive]
      exact (Nat.mul_le_mul_left U hfee).trans (Nat.le_add_left ..)
    · rw [ite_eq_right positive,Nat.mul_comm U 10]
      exact Nat.le_add_right ..
  have final := Nat.mul_le_mul_left U total
  rw [Nat.mul_add] at final
  change y.2.time ≤ s.time+U*K
  change x.2.time ≤ s.time+8*U+c.sampler.unit L*i at firstCost
  omega

theorem contract (c : Call) (bound : GammaWordsBound) (L : ℕ) :
    Contract (c.certificate bound) c.w L := by
  refine ⟨fun x _ h => ⟨x,h⟩,fun y m h => packet_unique c.w y m h,?_,?_,?_,?_⟩
  · intro x s F h z hz
    cases x
    obtain ⟨x,hx,next⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp next
    obtain ⟨mid,frame⟩ := c.sampled_state ⟨(),holds_left h⟩ hx
    have endState := (c.observe_tail bound mid hy).returned
    rw [c.decode_tail bound mid hy]
    exact replaceSlice h (fun _ hp => packet_domain hp.2) (frame.trans endState.frame) endState.packet.packet
  · intro x s F h
    cases x
    exact c.law bound ⟨(),holds_left h⟩
  · intro x s F h live place z hz K allow
    cases x
    exact c.time bound ⟨(),holds_left h⟩ live L place hz K allow
  · intro x prog s F h live atCode place cells width hc hw
    cases x
    have entry : c.port.entry s.mem := ⟨(),holds_left h⟩
    change s.pc+((lowered Call.sampledText).size+(lowered Success.branch).size) ≤ L at place
    apply Continues.bind (c.sampled_prefix L prog s F h live atCode.first (by omega) cells width hc hw)
    intro u hu
    have mid := (c.sampled_state entry hu).1
    have pc := c.sampled.return_pc s entry u hu
    have r := (Trace.Paths.chosen (c.branch_paths bound) u.2 mid).placed prog
      (c.sampled.running s entry live u hu) (pc ▸ atCode.second) L (by omega)
    exact Continues.pure r.1 (r.2.1.mono hc hw)

end Call

private def requestCall (r : Reduction) (a : Input) (w : Window) (p : ℕ)
    (h : callable r (.gamma p : Request a .gamma) w) : Call :=
  ⟨a,w,p,h.2.1,h.2.2⟩

def localCertificate (s : Image) : CodeCert s .gamma code := by
  intro r sm a w q hc
  cases q with
  | gamma p => exact (requestCall r a w p hc.1).certificate gammaWordsBound_holds

def certificate (s : Image) (part : s.part .gamma = code) : SlotCert s .gamma :=
  install part (localCertificate s)

end LinftySVP.Layered.Main.Impl.Gamma
