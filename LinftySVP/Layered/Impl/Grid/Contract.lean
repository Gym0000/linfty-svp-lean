import LinftySVP.Layered.Impl.Grid.Fibre

/-! Output-fibre contract for the original program. Only the placed cost of
the deterministic matrix preparation is used from its separate price proof.
A timeout has no success charge. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Grid
open Algorithm Structured Model Kit Compose
open private Original.same_text from LinftySVP.Layered.Impl.Grid.Original
open private Gate.body_equiv from LinftySVP.Layered.Impl.Grid.Gate
open private Compose.testTime from LinftySVP.Layered.Impl.Build.Sim
open scoped Classical

def MatrixPriceAt {r a} (j : Call r a) (w : Window) (L : ℕ) : Prop :=
  ∀ s : State, sized w a j.levels j.payload → MatrixCore.Input j w s.mem → s.halted=false →
    s.pc+(lowered MatrixCore.code).size ≤ L →
    Clock.Exits MatrixCore.code s (fun t => t.time ≤ s.time+2*w.unit L)

private theorem active_clock {r a} (j : Call r a) (w : Window) (fit : sized w a j.levels j.payload)
    (spec : ReductionSpec r) (initial s : State) (st : MatrixCore.Result j w s.mem) (L : ℕ)
    (live : s.halted=false) (prior : s.time ≤ initial.time+5*w.unit L)
    (place : s.pc+(lowered Gate.guard).size ≤ L) :
    Clock.Exits Gate.guard s (Fibre.Bill j w initial L) := by
  have nz : j.data.gamma.basis.det ≠ 0 := (j.reduced.valid spec).2
  let f := Gram.form j.data a.valid.1 nz
  have pos : 0 < s.mem 191 := by rw [st.divisor]; exact_mod_cast f.divisor_pos
  have dim := (Bounds.data_fits a.valid.1 nz j.width).1
  have small := (Bounds.budget_fits a).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
  have word : bits (s.mem 191) ≤ (w.env 0).width := by
    rw [st.divisor]; exact dim.trans (small.trans (Gamma.Preparation.width_fits a fit.2))
  let s1 := testState 191 (s.pc+(lowered (block Gamma.timeoutOps)).size+3) s
  have pc : s1.pc=s.pc+(lowered (block Gamma.timeoutOps)).size+3 := by simp [s1,testState_pc,pos]
  have atPc : s.pc+((lowered Machine.sampled).size+(lowered (block Gamma.timeoutOps)).size+3) ≤ L := place
  have room := st.packet.room
  have hi := w.above
  have test : s1.time ≤ s.time+w.unit L :=
    Compose.testTime (by omega) (by omega : 191 < w.hi) word
  have before : s1.time ≤ initial.time+6*w.unit L := by omega
  have together : s1.pc+((lowered Stage.code).size+(lowered (.seq Sampled.Call.text Tail.code)).size) ≤ L := by
    have fit := Gate.body_equiv.size
    change (lowered Stage.code).size+(lowered (.seq Sampled.Call.text Tail.code)).size=(lowered Machine.sampled).size at fit
    omega
  obtain ⟨m,step,_,ready⟩ := Stage.run j w fit nz s1.mem st
  have after : Clock.Exits (.seq Stage.code (.seq Sampled.Call.text Tail.code)) s1 (Fibre.Bill j w initial L) := by
    apply Clock.join (Clock.narrow (s := s1) step rfl (L := L) (by omega))
    intro v h
    have bill := Stage.paid a fit.2 L
    have time := h.time
    have endpc := h.pc
    exact Fibre.sampled j w fit (@spec) nz initial v L h.live (h.mem.symm ▸ ready) (by omega) (by omega)
  obtain ⟨mu,stop,result⟩ := Clock.retext Gate.body_equiv after
  have cond : (lowered Gate.guard) = Structured.Stmt.ifPos 191 (lowered Machine.sampled) (lowered (block Gamma.timeoutOps)) := rfl
  refine ⟨_,cond.symm ▸ StopsAt.ifTrue live pos stop,?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  exact result y hy

theorem charged {r a} (j : Call r a) (w : Window) (L : ℕ) (spec : ReductionSpec r)
    (price : MatrixPriceAt j w L) (s : State) (pre : (j.port w).entry s.mem) (live : s.halted=false)
    (place : s.pc+(lowered code).size ≤ L) :
    Clock.Exits code s (Fibre.Bill j w s L) := by
  obtain ⟨fit,packet⟩ := Call.input pre
  obtain ⟨u,k,front,hk,_,st⟩ := Frontend.run j w fit.2 s.mem packet
  have whole := Original.same_text.size
  change ((lowered Frontend.code).size+(lowered MatrixCore.code).size)+(lowered Gate.guard).size=(lowered code).size at whole
  let AtCore (v : State) := MatrixCore.Result j w v.mem ∧ v.halted=false ∧
    v.pc=s.pc+((lowered Frontend.code).size+(lowered MatrixCore.code).size) ∧ v.time ≤ s.time+5*w.unit L
  have before : Clock.Exits (.seq Frontend.code MatrixCore.code) s AtCore := by
    apply Clock.join (Clock.narrow (s := s) front live (L := L) (by omega))
    intro x hx
    have stx : MatrixCore.Input j w x.mem := hx.mem.symm ▸ st
    obtain ⟨u',i,p,_,_,last⟩ := MatrixCore.run j w fit x.mem stx
    have pc := hx.pc
    have mid := Clock.steps (s := x) p hx.live (L := L) (by omega)
    apply Clock.mono (Clock.pair mid (price x fit stx hx.live (by omega)))
    rintro y ⟨hy,bill⟩
    have time := hx.time
    have allowance := (Nat.mul_le_mul_left (Gamma.Charge.unit w (Gamma.Preparation.width a) L) hk).trans
      (Frontend.paid a fit.2 L)
    exact ⟨hy.mem.symm ▸ last,hy.live,by rw [hy.pc,pc,Nat.add_assoc],by omega⟩
  apply Clock.retext Original.same_text
  apply Clock.join before
  rintro y ⟨state,on,pc,time⟩
  exact active_clock j w fit (@spec) s y state L on time (by omega)

private theorem contract_for {r a} (j : Call r a) (w : Window) (L : ℕ) (spec : ReductionSpec r)
    (price : MatrixPriceAt j w L) (row : Row r (j.port w) w) : Contract row.cert w L := by
  refine ⟨fun x _ h => ⟨x,h⟩,row.unique,row.represented,row.distribution (@spec),?_,fun x => row.prefixes x L⟩
  intro x s F pre live place z hz K bound
  cases x
  have entry : (j.port w).entry s.mem := ⟨(),holds_left pre⟩
  have observed := Clock.observed (StopsAt.ofReturning row.cert.exec s entry live)
    (charged j w L (@spec) price s entry live place) hz
  exact observed K bound

def MatrixPrice (r : Reduction) : Prop := ∀ {a} (j : Call r a) (w : Window) (L : ℕ), MatrixPriceAt j w L

private theorem contract_of_price {r : Reduction} {N} (sm : SmallSolution N) (spec : ReductionSpec r)
    (price : MatrixPrice r) (a : Input) (w : Window) (q : Request a .grid)
    (domain : q.domain r) (width : q.widthOK) (L : ℕ) (row : Row r (protocol r sm a w q) w) :
    Contract row.cert w L := by
  cases q with
  | root g ell =>
    obtain ⟨he,hg⟩ := domain
    revert row
    rw [Call.root_port w sm g ell he hg (by (rw [← Layout.root_payload]; exact width))]
    exact fun z => contract_for _ w L (@spec) (price _ w L) z
  | shift d =>
    obtain ⟨ell,he,g,hg,rfl⟩ := active_data domain
    revert row
    rw [Call.shift_port w sm g ell he hg (by (rw [← Layout.shift_payload]; exact width))]
    exact fun z => contract_for _ w L (@spec) (price _ w L) z

end LinftySVP.Layered.Main.Impl.Grid
