import LinftySVP.Layered.Impl.Prime.Size
import LinftySVP.Layered.Impl.Prime.SamplerState
import LinftySVP.Layered.Impl.Prime.Execution
import LinftySVP.Layered.Proofs.PhaseCostBasic

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Model Kit Prepare Pilot

def sample : Text := .seq (clogOf 30 31) Draw.text
def sampleCells : Finset ℕ := {31,33,38,39,256}
def sampleBound (m r : ℕ) := (11+5*(Nat.clog 2 m)) + CoordinateDraw.ops m r

def bankReady (x : Memory) : Prop :=
  ∀ i, x (Draw.slot i).val = CoordinateDraw.initialRegs (Draw.params 1 0 (by decide) 0) i

structure SamplerInput (m r : ℕ) (x : Memory) : Prop where
  bank : bankReady x
  modulus : x 30 = m
  retries : x 32 = r
  one : x 3 = 1
  two : x 4 = 2
  zero : x 5 = 0

private theorem clog_pred {m : ℕ} (hm : 0 < m) : Nat.clog 2 m = (m-1).size := by
  apply le_antisymm
  · exact Nat.clog_le_of_le_pow (by have := Nat.lt_size_self (m-1); omega)
  · exact Nat.size_le.mpr (by have := Nat.le_pow_clog (by decide : 1 < 2) m; omega)

private def draw_run {m r : ℕ} (hm : 0 < m) (w : Window) (x : Memory) (hx : Draw.Ready m r hm x)
    (room : 257 ≤ w.hi) (width : (Draw.params m r hm 0).W ≤ (w.env 0).width) :
    Execution w Draw.text x (CoordinateDraw.ops m r) (uniform m r).value (fun u => Draw.answer m (u 33))
      (fun u => SameOutside {33,256} x u ∧ (u 33 = 0 ∨ ∃ a < m, u 33 = (a : ℤ)+1)) := by
  let c := Draw.params m r hm (x 33)
  let cert := Draw.certificate m r hm (x 33)
  have hp : holds ((Draw.protocol c).pre () ∗ emp) x :=
    by simpa using (show holds ((Draw.protocol c).pre ()) x from ⟨Draw.cells,hx.pre⟩)
  have entry : (Draw.protocol c).entry x := ⟨(),holds_left hp⟩
  let ret := cert.exec.strengthen (pre' := (· = x)) (fun u hu => by subst u; exact entry)
  have spec (L) := Draw.contract w m r hm (x 33) L room width
  refine ⟨ret,fun s hs => cert.bounded s (by rw [hs]; exact entry),?_,?_,?_,?_⟩
  · intro s hs z hz
    subst x
    exact Draw.returned w s hx 0 room width hz
  · intro s hs
    subst x
    exact Draw.distribution w s hx 0 room width
  · intro L s hs live place z hz
    have maxCount : (uniform m r).OpsLe (CoordinateDraw.ops m r) :=
      PhaseCosts.map_ops _ (CoordinateDraw.model_ops m r)
    exact (spec L).time () s emp (by rw [hs]; exact hp) live place z hz _ (fun k hk => maxCount (_,k) hk)
  · intro L prog s hs live placed place cells width' hc hw
    exact (spec L).prefix () prog s emp (by rw [hs]; exact hp) live placed place cells width' hc hw

theorem width_path {m r : ℕ} (hm : 0 < m) (w : Window) (x : Memory) (hx : SamplerInput m r x)
    (room : 257 ≤ w.hi) (word : bits (m : ℤ) ≤ (w.env 0).width) :
    ∃ u k, Steps w (clogOf 30 31) x u k ∧ k ≤ 11+5*(Nat.clog 2 m) ∧
      SameOutside ({31,38,39,256} : Finset ℕ) x u ∧ Draw.Ready m r hm u := by
  have reg : ctl < w.hi := by change 256 < _; omega
  have small : bits (2 : ℤ) ≤ (w.env 0).width := by change 2 ≤ _; simp [Window.env]
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := (cast_bits_le (by decide : 1 ≤ 2)).trans small
  have mwa : addressBits m ≤ (w.env 0).width := word
  let y := x.update 39 ((m : ℤ)-1)
  have step : Steps w (.atom (.sub 39 30 3)) x y 1 := by
    simpa [y,Named.Op.lower,bank,Op.eval,hx.modulus,hx.one] using
      (Steps.atom (w := w) (m := x) (.sub 39 30 3) (by intro q; simp [Named.Op.lower])
        (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,hx.modulus,hx.one,mwa,w1]; omega))
  have val : y 39 = ((m-1 : ℕ) : ℤ) := by simp [y]; omega
  obtain ⟨u,k,loop,count,keep,out⟩ := size_path (39 : Reg) (31 : Reg) (by decide) (by decide)
    (by decide) reg small y (by simp [y,Finsupp.update_apply,hx.zero]) (by simp [y,Finsupp.update_apply,hx.one])
    (by simp [y,Finsupp.update_apply,hx.two]) (val ▸ ((cast_bits_le (Nat.sub_le m 1)).trans word))
  have frame : SameOutside ({31,38,39,256}:Finset ℕ) x u :=
    ((SameOutside.refl _ x).update (a := 39) (by decide) _).trans (keep.mono (by decide))
  have eqn : (y 39).natAbs.size = Nat.clog 2 m := by rw [val,Int.natAbs_natCast,clog_pred hm]
  change k ≤ 5*(y 39).natAbs.size+10 at count
  change u 31 = ((y 39).natAbs.size : ℕ) at out
  rw [eqn] at count out
  refine ⟨u,1+k,step.seq loop,by omega,frame,?_,(frame 30 (by decide)).trans hx.modulus,out,
    (frame 32 (by decide)).trans hx.retries⟩
  intro i
  have fixed := frame (Draw.slot i).val (by cases i <;> decide)
  exact fixed.trans (hx.bank i)

def sample_execution {m r : ℕ} (hm : 0 < m) (w : Window) (x : Memory) (hx : SamplerInput m r x)
    (room : 257 ≤ w.hi) (word : bits (m : ℤ) ≤ (w.env 0).width)
    (width : (Draw.params m r hm 0).W ≤ (w.env 0).width) :
    Execution w sample x (sampleBound m r) (uniform m r).value (fun u => Draw.answer m (u 33))
      (fun u => SameOutside sampleCells x u ∧ (u 33 = 0 ∨ ∃ a < m, u 33 = (a : ℤ)+1)) := by
  let path := width_path hm w x hx room word
  let y := path.choose
  have part := path.choose_spec.choose_spec
  let first := (Execution.deterministic part.1 (fun _ => ()) (· = y) rfl () rfl).weaken
    part.2.1 (fun _ h => h)
  let next (v : Memory) (hv : v = y) :
      Execution w Draw.text v (CoordinateDraw.ops m r) (uniform m r).value (fun u => Draw.answer m (u 33))
        (fun u => SameOutside sampleCells x u ∧ (u 33 = 0 ∨ ∃ a < m, u 33 = (a : ℤ)+1)) := by
    subst v
    exact (draw_run hm w y part.2.2.2 room width).weaken le_rfl fun u hu => ⟨
      (part.2.2.1.mono (by decide : ({31,38,39,256}:Finset ℕ) ⊆ sampleCells)).trans
        (hu.1.mono (by decide : ({33,256}:Finset ℕ) ⊆ sampleCells)), hu.2⟩
  have joined := first.seq (g := fun _ => (uniform m r).value) next
  simpa only [sample,sampleBound,PMF.pure_bind] using joined

end LinftySVP.Layered.Main.Impl.Prime
