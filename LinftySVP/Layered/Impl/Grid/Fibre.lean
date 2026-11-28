import LinftySVP.Layered.Impl.Grid.Clock
import LinftySVP.Layered.Impl.Build.Sim

/-! Output-conditioned accounting across the unique draw, including its
native time surplus on the random-timeout fibre. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Grid.Fibre
open Algorithm Structured Model Kit Compose
open scoped Classical
open private Gate.tag_bounds from LinftySVP.Layered.Impl.Grid.Gate

def Bounded {α : Type} (c : Comp α) (v : α) (K : ℕ) := ∀ k, (v,k) ∈ c.dist.support → k ≤ K

def charge {n} (mode : Mode) (S : ℕ) (d : GridData n) (tag : ℤ) :=
  if 0 < tag ∧ tag.toNat-1 < (period d)^n then successFee mode n S else 0

theorem atom {n} (mode : Mode) (S : ℕ) (d : GridData n) (tag : ℤ) :
    (afterDraw mode S d tag).dist=PMF.pure (Sampler.publishTag mode d tag,charge mode S d tag) := by
  by_cases h : 0 < tag ∧ tag.toNat-1 < (period d)^n
  · simp only [afterDraw,Sampler.publishTag,charge,ite_eq_left h,costed,Comp.dist_pay_pure]
  · simp only [afterDraw,Sampler.publishTag,charge,ite_eq_right h,Comp.pure]

theorem splits {α : Type} (c : Comp ℤ) (f : ℤ → Comp α) (tag : ℤ) (out : α) (fee K : ℕ)
    (seen : tag ∈ c.value.support) (atom : (f tag).dist=PMF.pure (out,fee)) (budget : Bounded (c.bind f) out K) :
    ∃ i, Bounded c tag i ∧ i+fee ≤ K := by
  have ok : out ∈ (f tag).value.support := by simp [Comp.value,atom,PMF.pure_map]
  obtain ⟨i,j,fi,fj,total⟩ := Comp.bind_output_costs c f seen ok budget
  have h := fj fee (by rw [atom]; exact (PMF.mem_support_pure_iff ..).mpr rfl)
  exact ⟨i,fi,by omega⟩

theorem sampler_time (c : Sampled.Call) {s : State} (ready : c.pre s.mem) (live : s.halted=false)
    (L : ℕ) (place : s.pc+(lowered Sampled.Call.text).size ≤ L) {z} (hz : z∈(c.run.law s).support)
    (i : ℕ) (bound : Bounded c.law (z.2.mem 239) i) :
    z.2.time ≤ s.time+c.w.unit L+c.params.unit L*i := by
  obtain ⟨x,hx,tail⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp tail
  have first := c.observed ready hx
  let prog := List.replicate s.pc (.halt : Instr) ++ fragment ctl (lowered PrepDraw.code) s.pc
  have atPc : At prog s.pc (fragment ctl (lowered PrepDraw.code) s.pc) := by simpa [prog] using (At.self prog).right
  change s.pc+((lowered PrepDraw.code).size+(lowered Leaf.Draw.code).size) ≤ L at place
  have head := (first.placed prog live atPc L (by omega)).2.2
  have p : holds (Pilot.CoordinateDraw.pre c.params (c.params.m,c.params.r) ∗ emp) x.2.mem := by
    rw [sep_emp]; exact ⟨Sampler.footprint,first.returned.sampler⟩
  have pc := first.pc
  have draw := (Gamma.Draw.refinesAtPrice c.params rfl L).time (c.params.m,c.params.r) x.2 emp p
    (first.running live) (by change x.2.pc+(lowered Leaf.Draw.code).size ≤ L; omega) y hy i bound
  change y.2.time ≤ s.time+c.w.unit L+c.params.unit L*i
  change y.2.time ≤ x.2.time+c.params.unit L*i at draw
  omega

theorem surplus {U native i : ℕ} (cheap : 4*native ≤ U) (min : 25 ≤ i) : 18*U+native*i ≤ U*i := by
  have a := Nat.mul_le_mul_right i cheap
  have b := Nat.mul_le_mul_left U min
  rw [Nat.mul_assoc] at a
  omega

theorem tail_cost {r a} (j : Call r a) (w : Window) (fits : sized w a j.levels j.payload)
    (spec : ReductionSpec r) (nz : j.data.gamma.basis.det≠0) {s : State} {m : Memory} (live : s.halted=false)
    (h : Tail.Drawn j w nz m s.mem) (L : ℕ) (place : s.pc+(lowered Tail.code).size ≤ L) :
    Clock.Exits Tail.code s (fun z => readPacket w z.mem=Sampler.publishTag j.mode j.data (s.mem 239) ∧
      z.time ≤ s.time+w.unit L*(10+charge j.mode a.S j.data (s.mem 239))) := by
  obtain ⟨u,k,path,_,steps,_,out⟩ := Tail.paths j w fits nz h
  apply Clock.mono (Clock.steps path live place)
  intro z g
  refine ⟨g.mem ▸ out,g.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)⟩
  have ⟨nonneg,limit⟩ := h.range
  by_cases htag : 0 < s.mem 239
  · have rank : (s.mem 239).toNat-1 < (period j.data)^a.n := by omega
    rw [ite_eq_left htag,Tail.successBudget,ite_eq_left (@spec)] at steps
    rw [charge,ite_eq_left ⟨htag,rank⟩]
    cases j.mode <;> simp only [successFee] <;> omega
  · have no : ¬(0 < s.mem 239 ∧ (s.mem 239).toNat-1 < (period j.data)^a.n) := fun h => htag h.1
    rw [ite_eq_right htag] at steps
    simpa only [charge,ite_eq_right no,Nat.add_zero] using steps

variable {r : Reduction} {a : Input}
def Bill (j : Call r a) (w : Window) (start : State) (L : ℕ) (z : State) :=
  ∀ K, Bounded ((draw a.S j.data).bind (afterDraw j.mode a.S j.data)) (readPacket w z.mem) K →
    z.time ≤ start.time+w.unit L*K

private theorem raw_law (j : Call r a) (w : Window) (fits : sized w a j.levels j.payload) (nz) :
    (Stage.call j w fits nz).law=draw a.S j.data := congrArg Pilot.CoordinateDraw.model rfl

private theorem min_of_law (c : Comp ℤ) (m r : ℕ) (eq : c=Pilot.CoordinateDraw.model (m,r))
    (pos : 0 < r) {z : ℤ} (hz : z∈c.value.support) {i : ℕ} (hi : Bounded c z i) : 25 ≤ i := by
  subst c
  exact Gamma.ModelLaw.draw_fee_of_bound pos hz hi

private theorem algebra (U C F K i start before x z : ℕ)
    (prior : before ≤ start+7*U) (draw : x ≤ before+U+C*i) (tail : z ≤ x+U*(10+F))
    (cheap : 4*C ≤ U) (min : 25 ≤ i) (bill : i+F ≤ K) : z ≤ start+U*K := by
  have extra := surplus cheap min
  have total := Nat.mul_le_mul_left U bill
  rw [Nat.mul_add] at tail total
  omega

private theorem continuation {r a} (j : Call r a) (w : Window) (fits : sized w a j.levels j.payload)
    (spec : ReductionSpec r) (nz : j.data.gamma.basis.det≠0) (origin s u : State) (L native : ℕ)
    (on : u.halted=false) (place : u.pc+(lowered Tail.code).size ≤ L)
    (pre : Tail.Drawn j w nz s.mem u.mem)
    (seen : u.mem 239∈(draw a.S j.data).value.support)
    (prior : s.time ≤ origin.time+7*w.unit L) (cheap : 4*native ≤ w.unit L)
    (cost : ∀ i, Bounded (draw a.S j.data) (u.mem 239) i → u.time ≤ s.time+w.unit L+native*i) :
    Clock.Exits Tail.code u (Bill j w origin L) := by
  apply Clock.mono (tail_cost j w fits (@spec) nz on pre L place)
  rintro z ⟨out,time⟩ K budget
  rw [out] at budget
  let tag := u.mem 239
  obtain ⟨i,paid,tot⟩ := splits (draw a.S j.data) (afterDraw j.mode a.S j.data) tag _ _ K seen
    (atom j.mode a.S j.data tag) budget
  have lo := min_of_law (draw a.S j.data) ((period j.data)^a.n) (attempts a.n a.S) rfl
    (Implementation.ClosureThreshold.attempts_pos a.n a.S) seen paid
  exact algebra _ _ _ _ _ _ _ _ _ prior (cost i paid) time cheap lo tot

private theorem at_draw (c : Sampled.Call) (s : State) (L : ℕ) (on : s.halted=false)
    (pre : c.pre s.mem) (place : s.pc+(lowered Sampled.Call.text).size ≤ L) {x : ℕ × State}
    (hx : x∈(c.run.law s).support) :
    SameOutside Sampled.Call.writes s.mem x.2.mem ∧ x.2.mem 6=(period c.d:ℤ) ∧
    x.2.mem 239∈c.law.value.support ∧ 0 ≤ x.2.mem 239 ∧ x.2.mem 239 ≤ (c.modulus:ℤ) ∧
    (∀ i, Bounded c.law (x.2.mem 239) i → x.2.time ≤ s.time+c.w.unit L+c.params.unit L*i) := by
  obtain ⟨fr,rad,h⟩ := c.returns pre hx
  have g := Gate.tag_bounds c _ h
  exact ⟨fr,rad,h,g.1,g.2,fun i hi => sampler_time c pre on L place hx i hi⟩

private theorem finish_draw (j : Call r a) (w : Window) (fits : sized w a j.levels j.payload)
    (spec : ReductionSpec r) (nz : j.data.gamma.basis.det≠0) (origin s u : State) (L : ℕ)
    (c : Sampled.Call) (on : u.halted=false) (place : u.pc+(lowered Tail.code).size ≤ L)
    (ready : Stage.Ready j w fits nz s.mem)
    (window : c.w=w) (law : c.law=draw a.S j.data) (radix : period c.d=period j.data)
    (modulus : c.modulus=Gate.range j)
    (fr : SameOutside Sampled.Call.writes s.mem u.mem) (rad : u.mem 6=(period c.d:ℤ))
    (seen : u.mem 239∈c.law.value.support) (lo : 0 ≤ u.mem 239) (hi : u.mem 239 ≤ (c.modulus:ℤ))
    (cost : ∀ i, Bounded c.law (u.mem 239) i → u.time ≤ s.time+c.w.unit L+c.params.unit L*i)
    (prior : s.time ≤ origin.time+7*w.unit L) : Clock.Exits Tail.code u (Bill j w origin L) := by
  have own : Sampled.Call.writes ⊆ footprint w := (by decide : Sampled.Call.writes ⊆ Finset.range 258).trans Finset.subset_union_left
  rw [radix] at rad
  rw [modulus] at hi
  have post : Tail.Drawn j w nz s.mem u.mem := ⟨ready.continuation _ fr rad,⟨lo,hi⟩,fr.mono own⟩
  have cheap := c.price L
  rw [window] at cheap cost
  rw [law] at seen cost
  exact continuation j w fits (@spec) nz origin s u L _ on place post seen prior cheap cost

theorem sampled (j : Call r a) (w : Window) (fits : sized w a j.levels j.payload) (spec : ReductionSpec r)
    (nz : j.data.gamma.basis.det≠0) (start s : State) (L : ℕ) (live : s.halted=false)
    (pre : Stage.Ready j w fits nz s.mem)
    (prior : s.time ≤ start.time+7*w.unit L)
    (place : s.pc+(lowered (.seq Sampled.Call.text Tail.code)).size ≤ L) :
    Clock.Exits (.seq Sampled.Call.text Tail.code) s (Bill j w start L) := by
  let c := Stage.call j w fits nz
  let preLaw := c.run.law s
  have stops := StopsAt.ofReturning c.run s pre.sampling live
  let Seen (u : State) := ∃ z ∈ preLaw.support, z.2=u
  apply Clock.join (show Clock.Exits Sampled.Call.text s Seen from ⟨preLaw,stops,fun z hz => ⟨z,hz,rfl⟩⟩)
  rintro u ⟨x,hx,rfl⟩
  have pc := c.run.return_pc s pre.sampling x hx
  have on := c.run.running s pre.sampling live x hx
  change s.pc+((lowered Sampled.Call.text).size+(lowered Tail.code).size) ≤ L at place
  obtain ⟨fr,rad,seen,lo,hi,cost⟩ := at_draw c s L live pre.sampling (by omega) hx
  exact finish_draw j w fits (@spec) nz start s x.2 L c on (by omega) pre rfl
    (raw_law j w fits nz) rfl rfl fr rad seen lo hi cost prior

end LinftySVP.Layered.Main.Impl.Grid.Fibre
