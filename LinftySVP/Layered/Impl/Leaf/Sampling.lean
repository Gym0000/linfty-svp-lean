import LinftySVP.Layered.Impl.Leaf.Draw
import LinftySVP.Layered.Impl.Leaf.Limit
import LinftySVP.Layered.Impl.Prime.SamplerState
import LinftySVP.Layered.Impl.Prime.Execution
import LinftySVP.Layered.Proofs.PhaseCostBasic

/-! Initialize the physical fair-bit sampler while preserving the outer
proposal counter, then run the fixed sampler with that bank. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Sampling

open Algorithm Structured Model Kit Pilot

private def seedOps : Ops :=
  [.const 240 30,.const 241 31,.const 242 32,.const 243 33,
   .const 244 0,.const 245 0,.const 246 0,.const 247 0,
   .const 248 0,.const 249 0,.const 250 0,.const 251 0,
   .const 252 0,.const 253 0,.const 254 0,.const 255 0]

def seed : Text := block seedOps
def seedWrites : Finset ℕ := Finset.Ico 240 256
def code : Text := .seq seed Prime.Draw.text
def writes : Finset ℕ := seedWrites ∪ {33,256}

structure Args (m r : ℕ) (x : Memory) : Prop where
  modulus : x 30 = m
  width : x 31 = Nat.clog 2 m
  attempts : x 32 = r

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

private theorem seed_path {a r : ℕ} {w : Window} {m : Memory} (h : Args a r m)
    (pos : 0 < a) (room : 257 ≤ w.hi) :
    let u := evalBlock seedOps m
    Steps w seed m u 16 ∧ SameOutside seedWrites m u ∧ Prime.Draw.Ready a r pos u := by
  have wide : 6 ≤ (w.env 0).width := address_word (w := w) (addr := 33) (by omega)
  have safe : safeBlock w seedOps m := by
    simp only [seedOps,safeBlock,safeOp,Named.Op.lower,bankAddr,Op.instruction,operands,
      memoryAddresses,List.mem_cons,List.not_mem_nil,or_false,forall_eq]
    repeat' apply And.intro
    all_goals first | exact True.intro | (intro a h; cases h) |
      (change 6 ≤ _; exact wide) | (change 5 ≤ _; omega) | (change 0 ≤ _; omega) | omega
  have frame : SameOutside seedWrites m (evalBlock seedOps m) := by
    apply evalBlock_frame
    simp [seedOps,writesIn,Op.writeAddress,Named.Op.lower,bankAddr,seedWrites]
  refine ⟨Steps.block _ safe,frame,⟨?_,(frame 30 (by decide)).trans h.modulus,
    (frame 31 (by decide)).trans h.width,(frame 32 (by decide)).trans h.attempts⟩⟩
  intro i
  cases i <;> simp [seedOps,evalBlock,Named.Op.lower,bankAddr,Op.eval,Finsupp.update_apply,
    Prime.Draw.slot,Prime.Draw.params,Prime.Draw.port,CoordinateDraw.initialRegs,CoordinateDraw.Reg.ctorIdx]

private theorem param_width {a r : ℕ} (pos : 0 < a) (x : Memory) :
    (Prime.Draw.params a r pos (x 33)).W = (Prime.Draw.params a r pos 0).W := rfl

/-- The sampler starts with its actual four physical cells, returns the
one-based word or zero, and preserves all other words outside its seed. -/
def execution {a r : ℕ} (pos : 0 < a) (w : Window) (m : Memory) (h : Args a r m)
    (room : 257 ≤ w.hi) (width : (Prime.Draw.params a r pos 0).W ≤ (w.env 0).width) :
    Prime.Execution w code m (16+CoordinateDraw.ops a r) (uniform a r).value
      (fun u => Draw.decodeUniform a (u 33))
      (fun u => SameOutside writes m u ∧ (u 33 = 0 ∨ ∃ rank < a, u 33 = (rank : ℤ)+1)) := by
  have seeded := seed_path (w := w) h pos room
  have path := seeded.1
  have frame := seeded.2.1
  have ready := seeded.2.2
  let y := evalBlock seedOps m
  let first := Prime.Execution.deterministic path (fun _ => ()) (· = y) rfl () rfl
  let next (v : Memory) (hv : v = y) :
      Prime.Execution w Prime.Draw.text v (CoordinateDraw.ops a r) (uniform a r).value
        (fun u => Draw.decodeUniform a (u 33))
        (fun u => SameOutside writes m u ∧ (u 33 = 0 ∨ ∃ rank < a, u 33 = (rank : ℤ)+1)) := by
    subst v
    let c := Prime.Draw.params a r pos (y 33)
    let cert := Prime.Draw.certificate a r pos (y 33)
    have hp : holds ((Prime.Draw.protocol c).pre () ∗ emp) y :=
      by simpa using (show holds ((Prime.Draw.protocol c).pre ()) y from ⟨Prime.Draw.cells,ready.pre⟩)
    have entry : (Prime.Draw.protocol c).entry y := ⟨(),holds_left hp⟩
    let run := cert.exec.strengthen (pre' := (· = y)) (fun u hu => by subst u; exact entry)
    have bound := (param_width pos y).trans_le width
    have lawEq (s : State) (hs : s.mem = y) :
        (Prime.Draw.certificate a r pos (s.mem 33)).exec.law s = run.law s := by
      change (Prime.Draw.certificate a r pos (s.mem 33)).exec.law s =
        (Prime.Draw.certificate a r pos (y 33)).exec.law s
      rw [hs]
    have spec L := Prime.Draw.contract w a r pos (y 33) L room bound
    refine ⟨run,fun s hs => cert.bounded s (by rw [hs]; exact entry),?_,?_,?_,?_⟩
    · intro s hs z hz
      have init : Prime.Draw.Ready a r pos s.mem := by rw [hs]; exact ready
      obtain ⟨same,tag⟩ := Prime.Draw.returned w s init 0 room (by rw [hs]; exact bound)
        (by rwa [lawEq s hs])
      have same' : SameOutside ({33,256} : Finset ℕ) y z.2.mem := by simpa only [hs] using same
      exact ⟨(frame.mono Finset.subset_union_left).trans
        (same'.mono Finset.subset_union_right),tag⟩
    · intro s hs
      have init : Prime.Draw.Ready a r pos s.mem := by rw [hs]; exact ready
      simpa only [lawEq s hs, Prime.Draw.answer, Draw.decodeUniform] using
        Prime.Draw.distribution w s init 0 room (by rw [hs]; exact bound)
    · intro L s hs live place z hz
      have ops : (uniform a r).OpsLe (CoordinateDraw.ops a r) :=
        PhaseCosts.map_ops _ (CoordinateDraw.model_ops a r)
      exact (spec L).time () s emp (by rw [hs]; exact hp) live place z hz _ (fun k hk => ops (_,k) hk)
    · intro L prog s hs live placed place cells word hc hw
      exact (spec L).prefix () prog s emp (by rw [hs]; exact hp) live placed place cells word hc hw
  simpa only [code,PMF.pure_bind] using first.seq (g := fun _ => (uniform a r).value) next

end LinftySVP.Layered.Main.Impl.Leaf.Sampling
