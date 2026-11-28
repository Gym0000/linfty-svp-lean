import LinftySVP.Layered.Impl.Prime.CoreContract

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Model Kit

def code : Text := .seq Prepare.code core

/-- The remaining obligation concerns the actual fixed preparation text,
from the original wire representation with arbitrary scratch. -/
def PreparationPaths (a : Input) (ell : ℚ) (w : Window) : Prop :=
  ∀ m, holds ((Request.prime (a := a) ell).input w) m → ∃ v k,
    Steps w Prepare.code m v k ∧ 2*k ≤ overhead a.n a.S ∧
      SameOutside (footprint w) m v ∧ CoreEntry a ell w v

private def originalPort (a : Input) (ell : ℚ) (w : Window) :=
  wireAt (Request.prime (a := a) ell) w encode (primeSearch a.B ell)

private def fromOriginal (a : Input) (ell : ℚ) (w : Window) (he : ell ∈ scaleGrid a.B a.valid.1)
    (prep : PreparationPaths a ell w) (m : Memory) (h : (originalPort a ell w).entry m) :
    Execution w code m (overhead a.n a.S) ((primeSearch a.B ell).value.map encode) (readPacket w)
      (fun u => SameOutside (footprint w) m u ∧ PacketData w (readPacket w u) u) := by
  have ready : holds ((Request.prime (a := a) ell).input w) m := h.choose_spec
  have fit := ready.choose_spec.1
  let path := prep m ready
  let v := path.choose
  have p := path.choose_spec.choose_spec
  let run := prepared_execution a ell w he fit v p.2.2.2.base p.2.2.2.brkReg p.2.2.2.top p.2.2.2.regs
  exact (Execution.before p.1 run).weaken (by have := p.2.1; have := core_fee a ell w he fit; omega)
    fun u hu => ⟨p.2.2.1.trans hu.1,hu.2⟩

/-- Installation at the original C3 port requires only its deterministic
preparation paths. The stochastic continuation and all resource transport are discharged here. -/
def rowOfPreparation {N} (r : Reduction) (sm : SmallSolution N) (a : Input) (ell : ℚ) (w : Window)
    (he : ell ∈ scaleGrid a.B a.valid.1) (prep : PreparationPaths a ell w) :
    {c : Certificate code (Main.protocol r sm a w (.prime ell)) // ∀ L, Contract c w L} := by
  let p := originalPort a ell w
  let chosen := fromOriginal a ell w he prep
  let c : Certificate code p := {
    exec := Execution.select (t := code) (P := p.entry) (fun m hm => (chosen m hm).exec)
    ceiling := overhead a.n a.S
    bounded := fun s hs => (Execution.select_bound (t := code) _ s hs).le.trans ((chosen s.mem hs).bounded s rfl) }
  change {c : Certificate code p // ∀ L, Contract c w L}
  refine ⟨c,fun L => ?_⟩
  have eqn (s : State) (h : p.entry s.mem) : c.exec.law s = (chosen s.mem h).exec.law s :=
    Execution.select_law (t := code) (P := p.entry) (fun m hm => (chosen m hm).exec) s h
  refine ⟨fun _ _ h => ⟨(),h⟩,packet_unique w,?_,?_,?_,?_⟩
  · intro _ s F hs z hz
    have entry : p.entry s.mem := ⟨(),holds_left hs⟩
    rw [eqn s entry] at hz
    have out := (chosen s.mem entry).after s rfl z hz
    exact replaceSlice hs (fun _ h => packet_domain h.2) out.1 out.2.packet
  · intro _ s F hs
    have entry : p.entry s.mem := ⟨(),holds_left hs⟩
    rw [eqn s entry]
    exact ((chosen s.mem entry).distribution s rfl).trans (value_mapC ..).symm
  · intro _ s F hs live place z hz K cap
    have entry : p.entry s.mem := ⟨(),holds_left hs⟩
    rw [eqn s entry] at hz
    have costs := (chosen s.mem entry).time L s rfl live place z hz
    have supported : readPacket w z.2.mem ∈ (mapC encode (primeSearch a.B ell)).value.support := by
      rw [value_mapC,← (chosen s.mem entry).distribution s rfl]
      exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩
    obtain ⟨k,mem,fee⟩ := output_charge a ell supported
    exact costs.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (fee.trans (cap k mem))) _)
  · intro _ prog s F hs live placed place cells width hc hw
    have entry : p.entry s.mem := ⟨(),holds_left hs⟩
    rw [eqn s entry]
    exact (chosen s.mem entry).prefix L prog s rfl live placed place cells width hc hw

end LinftySVP.Layered.Main.Impl.Prime
