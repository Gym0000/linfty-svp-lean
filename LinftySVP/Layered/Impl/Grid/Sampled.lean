import LinftySVP.Layered.Impl.Grid.PrepDraw
import LinftySVP.Layered.Impl.Gamma.Trace
import LinftySVP.Layered.Impl.Gamma.ModelLaw

/-! A bounded stopping run for the coefficient scan, preparation and
rejection draw. The deterministic setup and physical fair-bit loop are
joined before the program placement and before the returned tag is known. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Grid.Sampled
open Algorithm Structured Model Kit Constructors Resources ResourceRulesReturning
open scoped Classical

structure Call where
  a : Input
  d : GridData a.n
  valid : d.gamma.basis.det ≠ 0
  input : Bounds.Inputs d (payloadBits a)
  w : Window
  fit : stdWidth a ≤ w.width
  p : ℕ
  above : 256 < p
  room : p+a.n*a.n ≤ w.hi

namespace Call
def form (c : Call) := Gram.form c.d c.a.valid.1 c.valid
def modulus (c : Call) := (period c.d)^c.a.n
theorem positive (c : Call) : 0 < c.modulus := pow_pos c.form.radix_pos _
def params (c : Call) := (Sampler.config c.modulus (attempts c.a.n c.a.S) c.positive).pilot
def pre (c : Call) := PrepDraw.Entry c.a c.d c.form c.p
def fuel (c : Call) := PrepDraw.setupFuel c.a.n (payloadBits c.a)
def law (c : Call) := Pilot.CoordinateDraw.model (c.params.m,c.params.r)
def drawRun (c : Call) := Gamma.Draw.execution c.params (rfl : c.params.base=240)

structure Prepared (c : Call) (m u : Memory) : Prop where
  sampler : Pilot.CoordinateDraw.pre c.params (c.params.m,c.params.r) (Heap.slice Sampler.footprint u)
  radix : u 6=(period c.d:ℤ)
  frame : SameOutside PrepDraw.writes m u

theorem paths (c : Call) : Gamma.Trace.Paths c.w PrepDraw.code c.pre c.fuel c.Prepared (fun _ => c.w.unit) := by
  intro s h
  obtain ⟨u,k,steps,count,frame,raw,radix⟩ := PrepDraw.prepared c.a c.d c.valid c.input c.w c.fit c.p s.mem
    c.above c.room h
  obtain ⟨v,mem,pc,live,placed⟩ := steps s rfl
  refine ⟨(k,v),count,pc,live,⟨mem ▸ raw,mem ▸ radix,mem ▸ frame⟩,?_⟩
  intro prog on atCode L atL
  have res := placed prog on atCode L atL
  have fee := (Nat.mul_le_mul_left (Gamma.Charge.unit c.w (Gamma.Preparation.width c.a) L) count).trans (PrepDraw.paid c.a c.fit L)
  exact ⟨res.run,res.prefix,res.time.trans (Nat.add_le_add_left fee _)⟩

def prep (c : Call) := Gamma.Trace.Paths.execution c.paths
theorem observed (c : Call) {s : State} (h : c.pre s.mem) {z : ℕ × State}
    (hz : z ∈ (c.prep.law s).support) :
    Gamma.Trace.Result c.w PrepDraw.code s c.fuel (c.Prepared s.mem) c.w.unit z :=
  Gamma.Trace.Paths.observed c.paths h hz

def text : Text := .seq PrepDraw.code Leaf.Draw.code
def run (c : Call) : Returning ctl (lowered text) c.pre := c.prep.seq c.drawRun
  (fun _ h _ hz => ⟨_,Sampler.footprint,(c.observed h hz).returned.sampler⟩)
  (fun _ => Pilot.CoordinateDraw.ops c.params.m c.params.r) (fun _ _ z _ => Gamma.Draw.bound c.params rfl z.2)

theorem bounded (c : Call) (s : State) (h : c.pre s.mem) :
    (c.run).bound s ≤ c.fuel+Pilot.CoordinateDraw.ops c.params.m c.params.r :=
  Nat.add_le_add_right (Gamma.Trace.Paths.bound c.paths s h) _

theorem distribution (c : Call) {s : State} (h : c.pre s.mem) :
    (c.run.law s).map (fun z => z.2.mem 239) = c.law.value := by
  change ((c.prep.law s).bind fun x => (c.drawRun.law x.2).map (fun y => (x.1+y.1,y.2))).map _ = _
  rw [PMF.map_bind,← PMF.bind_const (c.prep.law s) c.law.value]
  apply bind_congr_support
  intro x hx
  have rep := (c.observed h hx).returned
  have mid : holds (Pilot.CoordinateDraw.pre c.params (c.params.m,c.params.r) ∗ emp) x.2.mem := by
    rw [sep_emp]; exact ⟨Sampler.footprint,rep.sampler⟩
  rw [PMF.map_comp]
  exact (Gamma.Draw.refinesAtPrice c.params rfl 0).distribution _ x.2 emp mid

def writes := PrepDraw.writes ∪ Sampler.footprint

theorem returns (c : Call) {s : State} (h : c.pre s.mem) {z : ℕ × State}
    (hz : z ∈ (c.run.law s).support) :
    SameOutside writes s.mem z.2.mem ∧ z.2.mem 6=(period c.d:ℤ) ∧
      z.2.mem 239 ∈ c.law.value.support := by
  obtain ⟨x,hx,tail⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp tail
  have start := (c.observed h hx).returned
  obtain ⟨fr,hval⟩ := Gamma.Sampler.frames c.params rfl start.sampler hy
  exact ⟨(start.frame.mono Finset.subset_union_left).trans (fr.mono Finset.subset_union_right),
    (fr 6 (by decide)).trans start.radix,hval⟩

theorem width (c : Call) : c.params.W ≤ Gamma.Preparation.width c.a := by
  let X := Gamma.Preparation.scale c.a
  let R := X^2
  let D := 2^R
  have large : 10 ≤ X := Gamma.Preparation.scale_ge c.a
  have rn : c.params.m.size ≤ R := (Bounds.data_fits c.a.valid.1 c.valid c.input).2.2.trans (Bounds.budget_fits c.a)
  have kw : c.params.k ≤ R := (Nat.clog_le_of_le_pow (Nat.lt_size_self c.params.m).le).trans rn
  have mod : c.params.m ≤ D := (Nat.size_le.mp rn).le
  have kD : c.params.k ≤ D := kw.trans Nat.lt_two_pow_self.le
  have tr : c.params.r ≤ X := by
    have w := Implementation.ClosureThreshold.attempts_value c.a.n c.a.S
    have p : Implementation.ClosureThreshold.width c.a.n c.a.S ≤ payloadBits c.a := by unfold payloadBits bootstrapBits; omega
    exact w.trans (p.trans (by unfold X Gamma.Preparation.scale; omega))
  have xR : X ≤ R := Nat.le_self_pow (by decide) _
  have rD : c.params.r ≤ D := (tr.trans xR).trans Nat.lt_two_pow_self.le
  have bits : 2^c.params.k ≤ D := Nat.pow_le_pow_right (by decide) kw
  have top : c.params.top=257 := rfl
  have min : 265 ≤ D := (by decide : 265 ≤ 2^9).trans (Nat.pow_le_pow_right (by decide) (by omega : 9 ≤ R))
  have cap : c.params.cap ≤ 8*D := by unfold Pilot.CoordinateDraw.Params.cap; rw [top]; omega
  have ans := Nat.size_le_size cap
  rw [show 8*D=2^(R+3) by rw [pow_add]; exact Nat.mul_comm ..,Nat.size_pow] at ans
  exact ans.trans (show R+4 ≤ 4*R by omega)

theorem price (c : Call) (L : ℕ) : 4*c.params.unit L ≤ c.w.unit L := by
  let X := Gamma.Preparation.scale c.a
  let W := (c.w.env L).width
  let A := addressBits (max c.w.hi L)
  have large : 10 ≤ X := Gamma.Preparation.scale_ge c.a
  have env : W=c.w.width+A+2 := rfl
  have wide : 100*X^6 ≤ c.w.width := c.fit
  have top : c.params.top=257 := rfl
  have room := c.room
  have high := c.above
  have a : c.params.A L ≤ A := Nat.size_le_size (max_le_max (top.trans_le (by omega)) le_rfl)
  have p := Nat.pow_le_pow_left (Nat.add_le_add_right c.width 1) 2
  have x2 : 1 ≤ X^2 := Nat.one_le_pow _ _ (by omega)
  have sq : (4*X^2+1)^2 ≤ 25*X^4 :=
    (Nat.pow_le_pow_left (show 4*X^2+1 ≤ 5*X^2 by omega) 2).trans_eq (by ring)
  have part : (c.params.W+1)^2 ≤ 25*X^4 := p.trans sq
  have w4 : 100*X^4 ≤ W := (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_right (by omega : 0 < X) (by decide : 4 ≤ 6))).trans (by omega)
  have big : 17 ≤ W := by have := Nat.pow_le_pow_left large 6; omega
  have pay : 4*c.params.unit L ≤ 17*W := by change 4*(1+3*c.params.A L+(c.params.W+1)^2) ≤ _; omega
  have lim := pay.trans (Nat.mul_le_mul_right W big)
  change _ ≤ 1+3*A+(W+1)^2
  rw [← pow_two] at lim
  exact lim.trans ((Nat.pow_le_pow_left (Nat.le_succ W) 2).trans (Nat.le_add_left ..))

theorem time (c : Call) {s : State} (h : c.pre s.mem) (live : s.halted=false)
    (L : ℕ) (place : s.pc+(lowered text).size ≤ L) {z : ℕ × State} (hz : z ∈ (c.run.law s).support)
    (K : ℕ) (bill : ∀ j, (z.2.mem 239,j) ∈ c.law.dist.support → j ≤ K) :
    z.2.time ≤ s.time+c.w.unit L*K := by
  obtain ⟨x,hx,tail⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp tail
  have first := c.observed h hx
  let prog := List.replicate s.pc (.halt : Instr) ++ fragment ctl (lowered PrepDraw.code) s.pc
  have atPc : At prog s.pc (fragment ctl (lowered PrepDraw.code) s.pc) := by
    simpa [prog] using (At.self prog).right
  change s.pc+((lowered PrepDraw.code).size+(lowered Leaf.Draw.code).size) ≤ L at place
  have head := (first.placed prog live atPc L (by omega)).2.2
  have mid : holds (Pilot.CoordinateDraw.pre c.params (c.params.m,c.params.r) ∗ emp) x.2.mem := by
    rw [sep_emp]; exact ⟨Sampler.footprint,first.returned.sampler⟩
  have pc := first.pc
  have draw := (Gamma.Draw.refinesAtPrice c.params rfl L).time (c.params.m,c.params.r) x.2 emp mid
    (first.running live) (by change x.2.pc+(lowered Leaf.Draw.code).size ≤ L; omega) y hy K bill
  obtain ⟨_,supported⟩ := Gamma.Sampler.frames c.params rfl first.returned.sampler hy
  have tries : 0 < c.params.r := Implementation.ClosureThreshold.attempts_pos c.a.n c.a.S
  have min := Gamma.ModelLaw.draw_fee_of_bound tries supported bill
  have cK := Nat.mul_le_mul_right K (c.price L)
  have dK := Nat.mul_le_mul_left (c.w.unit L) (show 2 ≤ K by omega)
  change y.2.time ≤ s.time+c.w.unit L*K
  rw [Nat.mul_assoc] at cK
  change y.2.time ≤ x.2.time+c.params.unit L*K at draw
  omega

theorem prefixes (c : Call) {prog : Program} {s : State} {L cells wd : ℕ} (h : c.pre s.mem)
    (live : s.halted=false) (atPc : At prog s.pc (fragment ctl (lowered text) s.pc))
    (place : s.pc+(lowered text).size ≤ L) (hc : c.w.hi ≤ cells) (hw : (c.w.env L).width ≤ wd) :
    Continues prog s (c.run.law s) cells wd := by
  let x := Gamma.Trace.Paths.choose c.paths s
  have obs := Gamma.Trace.Paths.chosen c.paths s h
  change s.pc+((lowered PrepDraw.code).size+(lowered Leaf.Draw.code).size) ≤ L at place
  have placed := obs.placed prog live atPc.first L (by omega)
  change Continues prog s ((c.prep.law s).bind _) cells wd
  apply Continues.bind (Continues.pure placed.1 (placed.2.1.mono hc hw))
  intro y hy
  have known := c.observed h hy
  have entry : holds (Pilot.CoordinateDraw.pre c.params (c.params.m,c.params.r) ∗ emp) y.2.mem := by
    rw [sep_emp]; exact ⟨Sampler.footprint,known.returned.sampler⟩
  have cap := c.room
  have hi := c.above
  have cb : c.params.top ≤ cells := (show c.params.top=257 from rfl).trans_le (by omega)
  have wb := c.width.trans ((Gamma.Preparation.width_fits c.a c.fit).trans ((Kit.width_mono c.w L).trans hw))
  have pc := known.pc
  exact (Gamma.Draw.refinesAtPrice c.params rfl L).prefix (c.params.m,c.params.r) prog y.2 emp entry
    (known.running live) (pc ▸ atPc.second) (by change y.2.pc+(lowered Leaf.Draw.code).size ≤ L; omega) cells wd cb wb

end Call
end LinftySVP.Layered.Main.Impl.Grid.Sampled
