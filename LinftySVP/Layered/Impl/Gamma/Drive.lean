import LinftySVP.Layered.Impl.Gamma.Billing
import LinftySVP.Layered.Impl.Gamma.Trace
import LinftySVP.Layered.Impl.Gamma.ModelLaw

/-! The stopping run from the original Gamma entry through the fixed draw. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Gamma
open Algorithm Structured Model Kit Constructors Resources ResourceRulesReturning
open scoped Classical

structure Call where
  a : Input
  w : Window
  p : ℕ
  reachable : ∃ ell ∈ scaleGrid a.B a.valid.1, PrimeAt a ell p
  words : WordBound a (inputWords a.B p)

namespace Call

def port (c : Call) : Protocol :=
  wireAt (.gamma c.p : Request c.a .gamma) c.w (answerWords gammaWords) (Model.gamma c.a.B c.p)

theorem modulus (c : Call) : 2 ≤ c.p := by
  obtain ⟨_,_,h⟩ := c.reachable
  exact Preparation.radixRange h

theorem positive (c : Call) : 0 < c.p^c.a.n-1 := Preparation.rank_pos c.a c.modulus

theorem modulusWidth (c : Call) : c.p.size ≤ payloadBits c.a :=
  c.words (c.p : ℤ) (List.mem_append_right _ (by simp))

def fits (c : Call) :=
  sized c.w c.a (Request.gamma c.p : Request c.a .gamma).levels (inputWords c.a.B c.p)

theorem input {c : Call} {m : Memory} (h : c.port.entry m) :
    c.fits ∧ PacketData c.w (inputWords c.a.B c.p) m := by
  obtain ⟨x,d,wf,rep⟩ := h
  exact ⟨wf,packetData ⟨d,rep⟩⟩

def sampler (c : Call) := Sampler.params c.a c.p c.positive
def drawModel (c : Call) := Pilot.CoordinateDraw.model (c.sampler.m,c.sampler.r)
def draw (c : Call) := Draw.execution c.sampler (rfl : c.sampler.base = 240)
def prepFuel (c : Call) := 7+1000*(Preparation.scale c.a)^2

structure Prepared (c : Call) (m u : Memory) : Prop where
  fits : c.fits
  frame : SameOutside (footprint c.w) m u
  ready : Preparation.Ready c.a c.w c.p u
  sampler : Pilot.CoordinateDraw.pre c.sampler (c.sampler.m,c.sampler.r)
    (Heap.slice Sampler.footprint u)

structure Drawn (c : Call) (m : Memory) : Prop where
  fits : c.fits
  ready : Preparation.Ready c.a c.w c.p m
  value : m 239 ∈ c.drawModel.value.support

theorem prepare (c : Call) :
    Trace.Paths c.w Preparation.code c.port.entry c.prepFuel c.Prepared (fun _ L => 8*c.w.unit L) := by
  intro s entry
  obtain ⟨fit,data⟩ := c.input entry
  have word : payloadBits c.a ≤ (c.w.env 0).width :=
    (payload_fits_word c.a).trans (fit.2.trans (by change c.w.width ≤ c.w.width+_+2; omega))
  obtain ⟨first,f1,dim,radix,len,one,zero⟩ := header_run data (fun z hz => (c.words z hz).trans word)
  let m := evalBlock headerOps s.mem
  have packet := Preparation.packet_keep data (f1.mono (by decide))
  obtain ⟨u,k,run,gas,f2,ready,samp⟩ :=
    Preparation.body_run packet fit c.modulusWidth c.modulus dim radix len one zero
  obtain ⟨x,xm,xpc,xlive,firstPath⟩ := first s rfl
  obtain ⟨z,zm,zpc,zlive,nextPath⟩ := run x xm
  have same := ((f1.mono (by decide)).trans f2).mono (Preparation.workBank_owned c.w)
  refine ⟨(7+k,z),by unfold prepFuel; omega,?_,zlive ∘ xlive,⟨fit,zm ▸ same,zm ▸ ready,zm ▸ samp⟩,?_⟩
  · rw [zpc,xpc]
    exact Nat.add_assoc ..
  · intro prog live atCode L place
    change s.pc+((lowered (block headerOps)).size+(lowered Preparation.prepared).size) ≤ L at place
    have f := firstPath prog live atCode.first L (by omega)
    have n := nextPath prog (xlive live) (xpc ▸ atCode.second) L (by omega)
    refine ⟨by rw [run_add,f.run,PMF.pure_bind,n.run],
      f.prefix.append f.run (fun t ht => (PMF.mem_support_pure_iff _ _).mp ht ▸ n.prefix),?_⟩
    have fee := Billing.body_fee c.a fit.2 gas L
    have fTime := f.time
    have nTime := n.time
    change z.time ≤ s.time+8*c.w.unit L
    omega

def prep (c : Call) := Trace.Paths.execution c.prepare

theorem prep_observed (c : Call) {s : State} (h : c.port.entry s.mem) {z : ℕ × State}
    (hz : z ∈ (c.prep.law s).support) :
    Trace.Result c.w Preparation.code s c.prepFuel (c.Prepared s.mem) (fun L => 8*c.w.unit L) z :=
  Trace.Paths.observed c.prepare h hz

theorem prepared_pre (c : Call) {m u : Memory} (h : c.Prepared m u) :
    holds (Pilot.CoordinateDraw.pre c.sampler (c.sampler.m,c.sampler.r)) u := ⟨Sampler.footprint,h.sampler⟩

def sampledText : Text := .seq Preparation.code Draw.code

def sampled (c : Call) : Returning ctl (lowered sampledText) c.port.entry :=
  c.prep.seq c.draw
    (fun _ hs _ hz => ⟨_,c.prepared_pre (c.prep_observed hs hz).returned⟩)
    (fun _ => Pilot.CoordinateDraw.ops c.sampler.m c.sampler.r)
    (fun _ _ z _ => Draw.bound c.sampler rfl z.2)

theorem sampled_bound (c : Call) (s : State) (h : c.port.entry s.mem) :
    c.sampled.bound s ≤ c.prepFuel+Pilot.CoordinateDraw.ops c.sampler.m c.sampler.r := by
  change c.prep.bound s + _ ≤ _
  exact Nat.add_le_add_right (Trace.Paths.bound c.prepare s h) _

theorem draw_state (c : Call) {m : Memory} {s : State} (h : c.Prepared m s.mem) {z : ℕ × State}
    (hz : z ∈ (c.draw.law s).support) :
    c.Drawn z.2.mem ∧ SameOutside (footprint c.w) m z.2.mem := by
  obtain ⟨frame,supported⟩ := Sampler.frames c.sampler rfl h.sampler hz
  have own : Sampler.footprint ⊆ Preparation.workBank := by decide
  have rdy := h.ready
  exact ⟨⟨h.fits,⟨Preparation.packet_keep rdy.packet (frame.mono own),
    (frame 5 (by decide)).trans rdy.dim,(frame 6 (by decide)).trans rdy.radix,
    (frame 8 (by decide)).trans rdy.len,(frame 9 (by decide)).trans rdy.one,
    (frame 10 (by decide)).trans rdy.zero,(frame 15 (by decide)).trans rdy.digitPtr⟩,supported⟩,
    h.frame.trans (frame.mono (own.trans (Preparation.workBank_owned c.w)))⟩

theorem sampled_state (c : Call) {s : State} (h : c.port.entry s.mem) {z : ℕ × State}
    (hz : z ∈ (c.sampled.law s).support) :
    c.Drawn z.2.mem ∧ SameOutside (footprint c.w) s.mem z.2.mem := by
  obtain ⟨x,hx,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp rest
  exact c.draw_state (z := y) (c.prep_observed h hx).returned hy

theorem sampled_law (c : Call) {s : State} (h : c.port.entry s.mem) :
    (c.sampled.law s).map (fun z => z.2.mem 239) = c.drawModel.value := by
  change ((c.prep.law s).bind fun x => (c.draw.law x.2).map
    (fun y => (x.1+y.1,y.2))).map (fun z => z.2.mem 239) = _
  rw [PMF.map_bind,← PMF.bind_const (c.prep.law s) c.drawModel.value]
  apply bind_congr_support
  intro x hx
  have hs : holds (Pilot.CoordinateDraw.pre c.sampler (c.sampler.m,c.sampler.r) ∗ emp) x.2.mem := by
    simpa only [sep_emp] using c.prepared_pre (c.prep_observed h hx).returned
  rw [PMF.map_comp]
  change (c.draw.law x.2).map (fun z => z.2.mem 239) = c.drawModel.value
  exact (Draw.refinesAtPrice c.sampler rfl 0).distribution (c.sampler.m,c.sampler.r) x.2 emp hs

private theorem prep_placement {s : State} (L : ℕ)
    (h : s.pc+(lowered sampledText).size ≤ L) :
    s.pc+(lowered Preparation.code).size ≤ L := by
  change s.pc+((lowered Preparation.code).size+(lowered Draw.code).size) ≤ L at h
  omega

theorem sampled_time (c : Call) {s : State} (h : c.port.entry s.mem) (live : s.halted = false)
    (L : ℕ) (place : s.pc+(lowered sampledText).size ≤ L)
    {z : ℕ × State} (hz : z ∈ (c.sampled.law s).support) (K : ℕ)
    (bill : ∀ j, (z.2.mem 239,j) ∈ c.drawModel.dist.support → j ≤ K) :
    z.2.time ≤ s.time+8*c.w.unit L+c.sampler.unit L*K := by
  obtain ⟨x,hx,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp rest
  have before := c.prep_observed h hx
  let prog := List.replicate s.pc (.halt : Instr) ++ fragment ctl (lowered Preparation.code) s.pc
  have atPc : At prog s.pc (fragment ctl (lowered Preparation.code) s.pc) := by
    simpa [prog] using (At.self prog).right
  have h1 := (before.placed prog live atPc L (prep_placement L place)).2.2
  have p : holds (Pilot.CoordinateDraw.pre c.sampler (c.sampler.m,c.sampler.r) ∗ emp) x.2.mem := by
    simpa only [sep_emp] using c.prepared_pre before.returned
  have pc := before.pc
  change s.pc+((lowered Preparation.code).size+(lowered Draw.code).size) ≤ L at place
  have h2 := (Draw.refinesAtPrice c.sampler rfl L).time (c.sampler.m,c.sampler.r) x.2 emp p
    (before.running live) (by omega) y hy K bill
  change y.2.time ≤ s.time+8*c.w.unit L+c.sampler.unit L*K
  omega

theorem sampled_prefix (c : Call) (L : ℕ) : FragmentPrefix c.sampled (c.port.pre ()) L (c.w.env L) := by
  intro prog s F input live atPc place cells width hc hw
  have entry : c.port.entry s.mem := ⟨(),holds_left input⟩
  let x := Trace.Paths.choose c.prepare s
  have obs := Trace.Paths.chosen c.prepare s entry
  have interim := obs.placed prog live atPc.first L (prep_placement L place)
  have prep : Continues prog s (c.prep.law s) cells width :=
    Continues.pure interim.1 (interim.2.1.mono hc hw)
  change Continues prog s ((c.prep.law s).bind _) cells width
  apply Continues.bind prep
  intro y hy
  have known := c.prep_observed entry hy
  have h : holds (Pilot.CoordinateDraw.pre c.sampler (c.sampler.m,c.sampler.r) ∗ emp) y.2.mem := by
    simpa only [sep_emp] using c.prepared_pre known.returned
  have addr : 257 ≤ c.w.hi := by
    have above := c.w.above
    have enough := scratch_fits known.returned.fits
    unfold scratchStart at enough
    omega
  have cb : c.sampler.top ≤ cells := (Sampler.top_eq c.positive).trans_le (addr.trans hc)
  have wb : c.sampler.W ≤ width := (Billing.draw_width c.a c.positive c.modulusWidth).trans
    ((Preparation.width_fits c.a known.returned.fits.2).trans ((width_mono c.w L).trans hw))
  have pc := known.pc
  change s.pc+((lowered Preparation.code).size+(lowered Draw.code).size) ≤ L at place
  exact (Draw.refinesAtPrice c.sampler rfl L).prefix (c.sampler.m,c.sampler.r)
    prog y.2 emp h (known.running live) (pc ▸ atPc.second) (by omega) cells width cb wb

end Call
end LinftySVP.Layered.Main.Impl.Gamma
