import LinftySVP.Layered.Impl.Grid.Tail

/-! Stopped execution below the determinant guard. The stage, draw and
publication use the same intermediate memory and the same random tag. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Grid.Gate
open Algorithm Structured Model Kit Constructors Resources ResourceRulesReturning
open scoped Classical

variable {r : Reduction} {a : Input}
def range (j : Call r a) := (period j.data)^a.n
def draws (j : Call r a) := Pilot.CoordinateDraw.ops (range j) (attempts a.n a.S)
def sampledFuel (j : Call r a) := PrepDraw.setupFuel a.n (payloadBits a)+draws j
def fuel (j : Call r a) := 10+(Stage.fuel a.n+(sampledFuel j+Tail.fuel j))
def guard : Text := .ifPos 191 Machine.sampled (block Gamma.timeoutOps)
def law (j : Call r a) :=
  if j.data.gamma.basis.det=0 then PMF.pure [-3] else ((draw a.S j.data).bind (afterDraw j.mode a.S j.data)).value

private theorem body_equiv : Link.Equiv (.seq Stage.code (.seq Sampled.Call.text Tail.code)) Machine.sampled := by
  intro pc
  simp only [Stage.code,Sampled.Call.text,PrepDraw.code,Tail.code,Machine.sampled,Machine.sample,Machine.sequence,
    List.foldr_cons,List.foldr_nil,Link.fragment_seq,Link.fragment_skip,Link.size_seq,Link.size_skip,
    Nat.add_zero,List.append_nil,List.append_assoc,Nat.add_assoc]
  rfl

private def sample_only (c : Sampled.Call) (m : Memory) (pre : c.pre m) :
    Prime.Execution c.w Sampled.Call.text m (c.fuel+Pilot.CoordinateDraw.ops c.params.m c.params.r)
      c.law.value (fun u => u 239) (fun u => SameOutside Sampled.Call.writes m u ∧
        u 6=(period c.d:ℤ) ∧ u 239∈c.law.value.support) := by
  let exec := c.run.strengthen (pre' := (·=m)) (fun u eq => eq.symm ▸ pre)
  refine ⟨exec,?_,?_,?_,?_,?_⟩
  · rintro s rfl; exact c.bounded s pre
  · rintro s rfl z hz; exact c.returns pre hz
  · rintro s rfl; exact c.distribution pre
  · rintro L s rfl live place z hz
    let K := Pilot.CoordinateDraw.ops c.params.m c.params.r
    have bill (k : ℕ) (h : (z.2.mem 239,k) ∈ c.law.dist.support) : k ≤ K :=
      Pilot.CoordinateDraw.model_ops c.params.m c.params.r _ h
    exact (c.time pre live L place hz K bill).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_left ..)) _)
  · rintro L prog s rfl live link place cells word hc hw
    exact c.prefixes pre live link place hc hw

private theorem model_input (j : Call r a) (w : Window) (fit : sized w a j.levels j.payload)
    (nz : j.data.gamma.basis.det≠0) : (Stage.call j w fit nz).law = draw a.S j.data := by
  apply congrArg Pilot.CoordinateDraw.model
  rfl

private theorem range_of_law (c : Comp ℤ) (M R : ℕ) (e : c=Pilot.CoordinateDraw.model (M,R))
    (pos : 0<M) (z : ℤ) (tag : z ∈ c.value.support) : 0 ≤ z ∧ z ≤ (M:ℤ) := by
  rw [e] at tag
  exact @Gamma.tag_range M R pos z tag

private theorem tag_bounds (c : Sampled.Call) (z : ℤ) (h : z ∈ c.law.value.support) :
    0 ≤ z ∧ z ≤ (c.modulus:ℤ) :=
  range_of_law c.law c.modulus c.params.r (congrArg Pilot.CoordinateDraw.model
    (show (c.params.m,c.params.r)=(c.modulus,c.params.r) from rfl)) c.positive z h

private def lift_sample {w : Window} {m : Memory} {M : Comp ℤ} {K : ℕ} {rad : ℕ}
    (post : Memory → Prop)
    (lift : ∀ u, SameOutside Sampled.Call.writes m u → u 6=(rad:ℤ) → u 239∈M.value.support → post u)
    (source : Prime.Execution w Sampled.Call.text m K M.value (fun u => u 239)
      (fun u => SameOutside Sampled.Call.writes m u ∧ u 6=(rad:ℤ) ∧ u 239∈M.value.support)) :
    Prime.Execution w Sampled.Call.text m K M.value (fun u => u 239) post :=
  source.weaken le_rfl (fun u h => lift u h.1 h.2.1 h.2.2)

private def prepared_sampler (c : Sampled.Call) (j : Call r a) (w : Window) (nz : j.data.gamma.basis.det≠0) (m : Memory)
    (pre : c.pre m)
    (continuation : ∀ u, SameOutside Sampled.Call.writes m u → u 6=(period c.d:ℤ) →
      Success.Entry (a := a) (mode := j.mode) (Gram.form j.data a.valid.1 nz) (j.arrays w) w u)
    (rangeEq : c.modulus=range j) :
    Prime.Execution c.w Sampled.Call.text m (c.fuel+Pilot.CoordinateDraw.ops c.params.m c.params.r)
      c.law.value (fun u => u 239) (Tail.Drawn j w nz m) := by
  apply lift_sample (M := c.law) (rad := period c.d) (Tail.Drawn j w nz m) _ (sample_only c m pre)
  intro u fr rad htag
  have owned : Sampled.Call.writes ⊆ footprint w := (by decide : Sampled.Call.writes ⊆ Finset.range 258).trans Finset.subset_union_left
  have range := tag_bounds c (u 239) htag
  rw [rangeEq] at range
  exact ⟨continuation u fr rad,range,fr.mono owned⟩

private def transport {w v : Window} {K J : ℕ} {M N : Comp ℤ} {m : Memory} {post : Memory → Prop}
    (window : w=v) (budget : K=J) (model : M=N)
    (exec : Prime.Execution w Sampled.Call.text m K M.value (fun u => u 239) post) :
    Prime.Execution v Sampled.Call.text m J N.value (fun u => u 239) post := by
  subst v J N
  exact exec

def sampler (j : Call r a) (w : Window) (fit : sized w a j.levels j.payload)
    (nz : j.data.gamma.basis.det≠0) (m : Memory) (h : Stage.Ready j w fit nz m) :
    Prime.Execution w Sampled.Call.text m (sampledFuel j) (draw a.S j.data).value (fun u => u 239) (Tail.Drawn j w nz m) := by
  let c := Stage.call j w fit nz
  have bound : c.fuel+Pilot.CoordinateDraw.ops c.params.m c.params.r=sampledFuel j := rfl
  have size : c.modulus=range j := rfl
  have radix : period c.d=period j.data := rfl
  have close (u : Memory) (fr : SameOutside Sampled.Call.writes m u) (rad : u 6=(period c.d:ℤ)) :=
    h.continuation u fr (rad.trans (congrArg (fun t : ℕ => (t:ℤ)) radix))
  let run := prepared_sampler c j w nz m h.sampling close size
  exact @transport c.w w _ (sampledFuel j) c.law (draw a.S j.data) m (Tail.Drawn j w nz m)
    (show c.w=w from rfl) bound (model_input j w fit nz) run

def finish (j : Call r a) (w : Window) (fit : sized w a j.levels j.payload)
    (nz : j.data.gamma.basis.det≠0) (m : Memory) (h : Stage.Ready j w fit nz m) :
    Prime.Execution w (.seq Sampled.Call.text Tail.code) m (sampledFuel j+Tail.fuel j)
      ((draw a.S j.data).bind (afterDraw j.mode a.S j.data)).value (readPacket w) (Tail.End w m) := by
  let s := sampler j w fit nz m h
  let tag := fun z => PMF.pure (Sampler.publishTag j.mode j.data z)
  let next := s.seq (g := tag) (fun _ hy => Tail.execution j w fit nz hy)
  exact RunLink.model (Sampler.draw_value j.mode a.S j.data).symm next

theorem exists_execution (j : Call r a) (w : Window) (fit : sized w a j.levels j.payload)
    (m : Memory) (state : MatrixCore.Result j w m) :
    Nonempty (Prime.Execution w guard m (fuel j) (law j) (readPacket w) (Tail.End w m)) := by
  have cap := state.packet.room
  have high := w.above
  have room : 256 < w.hi := by omega
  by_cases zero : j.data.gamma.basis.det=0
  · have eq : Coefficients.divisor j.data a.valid.1=0 := by
      by_contra h
      exact Gram.original_det_of_positive j.data a.valid.1 (Nat.pos_of_ne_zero h) zero
    have stop : m 191=0 := by rw [state.divisor,eq]; rfl
    have len : 0<j.payload.length := by simp [Call.payload,Layout.payload]
    obtain ⟨path,fr,packet⟩ := timeout_run 191 Machine.sampled state.packet len stop
    let u := (evalBlock Gamma.timeoutOps m).update ctl 1
    have read : readPacket w u=[-3] := packet_unique w _ _ ⟨footprint w,packet.packet⟩
    have post : Tail.End w m u := ⟨fr,read.symm ▸ packet⟩
    rw [law,ite_eq_left zero]
    exact ⟨(Prime.Execution.deterministic path (readPacket w) _ post _ read).weaken (by unfold fuel; omega) (fun _ h => h)⟩
  · obtain ⟨v,st,fr,ready⟩ := Stage.run j w fit zero m state
    have sm := MatrixCore.price fit.2 (b := Gamma.Preparation.width a) le_rfl
    let joined := Prime.Execution.before (st.toSteps sm) (finish j w fit zero v ready)
    let all := RunLink.text body_equiv joined
    let f := Gram.form j.data a.valid.1 zero
    have positive : 0 < m 191 := by rw [state.divisor]; exact_mod_cast f.divisor_pos
    have width := (Bounds.data_fits a.valid.1 zero j.width).1
    have small := (Bounds.budget_fits a).trans (Nat.le_mul_of_pos_left _ (by decide : 0<4))
    have word : bits (m 191) ≤ (w.env 0).width := by
      rw [state.divisor]
      exact width.trans (small.trans (Gamma.Preparation.width_fits a fit.2))
    let guarded := Prime.Execution.ifTrue 191 positive room word all (block Gamma.timeoutOps)
    rw [law,ite_eq_right zero]
    exact ⟨guarded.weaken (by unfold fuel; omega) (fun u e => e.prepend fr)⟩

end LinftySVP.Layered.Main.Impl.Grid.Gate
