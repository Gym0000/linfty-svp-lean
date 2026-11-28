import LinftySVP.Layered.Impl.Grid.Stage
import LinftySVP.Layered.Impl.Grid.RunLink
import LinftySVP.Layered.Impl.Grid.Timeout

namespace LinftySVP.Layered.Main.Impl.Grid.Tail
open Algorithm Structured Model Kit
open scoped Classical
noncomputable section

variable {r : Reduction} {a : Input}
def code : Text := .ifPos 239 Machine.success (block Gamma.timeoutOps)

def successBudget (j : Call r a) :=
  if ReductionSpec r then overhead a.n a.S else Success.fuel j.data (Bounds.budget a.n (payloadBits a))

def fuel (j : Call r a) := successBudget j+10

structure End (w : Window) (start final : Memory) : Prop where
  frame : SameOutside (footprint w) start final
  packet : PacketData w (readPacket w final) final

theorem End.prepend {w m u v} (first : SameOutside (footprint w) m u) (out : End w u v) : End w m v :=
  ⟨first.trans out.frame,out.packet⟩

theorem positive_path (j : Call r a) (w : Window) (fits : sized w a j.levels j.payload)
    (nz : j.data.gamma.basis.det≠0) {m : Memory} (k : ℕ) (rank : k<(period j.data)^a.n)
    (tag : m 239=((k+1:ℕ):ℤ))
    (ready : Success.Entry (a := a) (mode := j.mode) (Gram.form j.data a.valid.1 nz) (j.arrays w) w m) :
    ∃ u t, Steps w Machine.success m u t ∧ t ≤ successBudget j ∧ SameOutside (footprint w) m u ∧
      PacketData w (resultWords j.mode j.data (point j.data k)) u := by
  obtain ⟨room,space⟩ := j.space w fits
  by_cases spec : ReductionSpec r
  · rw [successBudget,ite_eq_left (@spec)]
    exact SuccessFee.physical nz (j.arrays w) k fits.2 rank tag (Sharp.root spec j.scale j.reduced)
      room le_rfl space (j.returnWidth fits.2) ready
  · rw [successBudget,ite_eq_right spec]
    obtain ⟨bounds,canon⟩ := SuccessBounds.window fits.2
    exact Success.run nz (j.arrays w) k (payloadBits a) rank tag j.width room le_rfl space
      (j.returnWidth fits.2) ready bounds canon

structure Drawn (j : Call r a) (w : Window) (nz : j.data.gamma.basis.det≠0) (start m : Memory) : Prop where
  ready : Success.Entry (a := a) (mode := j.mode) (Gram.form j.data a.valid.1 nz) (j.arrays w) w m
  range : 0 ≤ m 239 ∧ m 239 ≤ (((period j.data)^a.n:ℕ):ℤ)
  frame : SameOutside (footprint w) start m

theorem paths (j : Call r a) (w : Window) (fits : sized w a j.levels j.payload)
    (nz : j.data.gamma.basis.det≠0) {start m : Memory} (h : Drawn j w nz start m) :
    ∃ u k, Steps w code m u k ∧ k ≤ fuel j ∧
      (k ≤ if 0 < m 239 then 1+successBudget j else 10) ∧ End w start u ∧
      readPacket w u=Sampler.publishTag j.mode j.data (m 239) := by
  have cap := h.ready.packet.packet.room
  have above := w.above
  have room : 256 < w.hi := by omega
  have ⟨nonneg,upper⟩ := h.range
  by_cases positive : 0 < m 239
  · let k := (m 239).toNat-1
    have val : m 239=((k+1:ℕ):ℤ) := by dsimp [k]; omega
    have bound : k<(period j.data)^a.n := by dsimp [k]; omega
    have wide := (Bounds.data_fits a.valid.1 nz j.width).2.2
    have enough := Bounds.budget_fits a
    have big := Gamma.Preparation.width_fits a fits.2
    have wd : (Bounds.budget a.n (payloadBits a)) ≤ (w.env 0).width :=
      enough.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<4)).trans big)
    have word : bits (m 239) ≤ (w.env 0).width := val ▸ (Nat.size_le_size (Nat.succ_le_of_lt bound)).trans (wide.trans wd)
    obtain ⟨u,i,path,cost,frame,p⟩ := positive_path j w fits nz k bound val h.ready
    have read := packet_unique w _ _ ⟨footprint w,p.packet⟩
    have out : readPacket w u=resultWords j.mode j.data (point j.data k) := read
    have run := Steps.ifTrue (r := (239:Fin 256)) (b := block Gamma.timeoutOps) positive room word path
    exact ⟨u,_,run,by unfold fuel; omega,by rw [ite_eq_left positive]; omega,
      ⟨h.frame.trans frame,out.symm ▸ p⟩,by rw [out]; simp [Sampler.publishTag,positive,k,bound]⟩
  · have zero : m 239=0 := by omega
    have nonempty : 0 < j.payload.length := by simp [Call.payload,Layout.payload]
    obtain ⟨run,fr,p⟩ := timeout_run 239 Machine.success h.ready.packet.packet nonempty zero
    let u := (evalBlock Gamma.timeoutOps m).update ctl 1
    have read : readPacket w u=[-3] := packet_unique w _ _ ⟨footprint w,p.packet⟩
    exact ⟨u,10,run,by unfold fuel; omega,by rw [ite_eq_right positive],⟨h.frame.trans fr,read.symm ▸ p⟩,
      by rw [read]; simp [Sampler.publishTag,zero]⟩

def execution (j : Call r a) (w : Window) (fits : sized w a j.levels j.payload)
    (nz : j.data.gamma.basis.det≠0) {start m : Memory} (h : Drawn j w nz start m) :
    Prime.Execution w code m (fuel j) (PMF.pure (Sampler.publishTag j.mode j.data (m 239)))
      (readPacket w) (End w start) := by
  let witness := paths j w fits nz h
  let u := witness.choose
  let k := witness.choose_spec.choose
  have spec := witness.choose_spec.choose_spec
  exact (Prime.Execution.deterministic spec.1 (readPacket w) (End w start) spec.2.2.2.1 _ spec.2.2.2.2).weaken
    spec.2.1 (fun _ h => h)

end
end LinftySVP.Layered.Main.Impl.Grid.Tail
