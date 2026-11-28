import LinftySVP.Layered.Impl.Merge.Draw

/-! The sampler borrows the three parameter cells alongside its output cell.
Its framed postcondition returns their exact input values to the next report. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.DrawPinned
open Algorithm Structured Kit Model Pilot
open private Draw.core Draw.entry Draw.decode from LinftySVP.Layered.Impl.Merge.Draw
open private CoordinateDraw.data_read from LinftySVP.Layered.Pilot.CoordinateDraw

def coreWrites : Finset ℕ := insert 123 (Finset.Icc 240 256)
def writes := Retention.seedWrites ∪ coreWrites ∪ Retention.resultWrites

private def core (a : Input) (w : Window) (m : Memory) (room : 257 ≤ w.hi) (wide : stdWidth a ≤ w.width)
    (input : (Sampler.port a).pre ((q a.n).den,attempts a.n a.S) (Heap.slice Retention.owned m)) :
    Prime.Execution w Sampler.core m (CoordinateDraw.ops (q a.n).den (attempts a.n a.S))
      (CoordinateDraw.model ((q a.n).den,attempts a.n a.S)).value (fun z => z 123)
      (fun z => SameOutside coreWrites m z ∧ ∃ b : ℕ, z 123 = b ∧ b ≤ (q a.n).den) := by
  let old := Draw.core a w m room wide input
  refine {old with after := ?_}
  intro s hs z hz
  obtain ⟨fr,range⟩ := old.after s hs z hz
  let c := Sampler.params a
  let x := ((q a.n).den,attempts a.n a.S)
  have pre : holds ((Sampler.port a).pre x ∗ emp) s.mem := hs ▸ Draw.entry input
  have post := (Sampler.contract a w room wide 0).represents x s emp pre z hz
  have before : holds (c.cells c.old) m := holds_right (P := Regs CoordinateDraw.bank c.base (CoordinateDraw.initialRegs c))
    (show holds (CoordinateDraw.owned c ⟨CoordinateDraw.initialRegs c,c.old⟩) m from ⟨Retention.owned,input.2⟩)
  have after : holds (c.cells (z.2.mem 123)) z.2.mem :=
    holds_right (show holds (CoordinateDraw.post c (z.2.mem 123)) z.2.mem from holds_left post)
  have same (p : CoordinateDraw.Port) (h : p ≠ .output) : z.2.mem (c.ptr p) = m (c.ptr p) := by
    have v := CoordinateDraw.data_read after p
    have u := CoordinateDraw.data_read before p
    rw [v,u]; cases p <;> first | rfl | contradiction
  refine ⟨?_,range⟩
  intro i hi
  by_cases owned : i ∈ Retention.owned
  · have rest : Retention.owned ⊆ coreWrites ∪ {47,49,50} := by decide
    rcases Finset.mem_union.mp (rest owned) with bad|port
    · exact False.elim (hi bad)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at port
      rcases port with rfl|rfl|rfl
      · exact same .attempts (by decide)
      · exact same .modulus (by decide)
      · exact same .width (by decide)
  · exact fr i owned

def execution (a : Input) (w : Window) (m : Memory) (room : 257 ≤ w.hi) (wide : stdWidth a ≤ w.width)
    (one : m 13 = 1) (modulus : m 49 = ((q a.n).den : ℕ)) (width : m 50 = (Nat.clog 2 (q a.n).den : ℕ))
    (trials : m 47 = (attempts a.n a.S : ℕ)) (numerator : m 48 = ((q a.n).num.natAbs : ℕ))
    (dw : (q a.n).den.size ≤ (w.env 0).width) (nw : (q a.n).num.natAbs.size ≤ (w.env 0).width) :
    Prime.Execution w Machine.retention m (Draw.bound a) (bernoulli (q a.n) (attempts a.n a.S)).value Draw.read
      (fun z => SameOutside writes m z ∧ z 3 = Retention.flag (Draw.read z) ∧ z 66 = Retention.stop (Draw.read z)) := by
  let u := evalBlock Machine.seedSampler m
  obtain ⟨seed,f,pre⟩ := Retention.seed_steps a w m room modulus width trials
  let first := Prime.Execution.deterministic seed (fun _ => ()) (· = u) rfl () rfl
  let draw := core a w u room wide pre
  let next (v : Memory) (h : SameOutside coreWrites u v ∧ ∃ b : ℕ, v 123 = b ∧ b ≤ (q a.n).den) :
      Prime.Execution w (.seq Machine.readSampler .skip) v 10 (PMF.pure (Sampler.decision a (v 123))) Draw.read
        (fun z => SameOutside writes m z ∧ z 3 = Retention.flag (Draw.read z) ∧ z 66 = Retention.stop (Draw.read z)) := by
    let b := h.2.choose
    have tag := h.2.choose_spec.1
    let paths := Retention.read_steps a w v room ((h.1 13 (by decide)).trans ((f 13 (by decide)).trans one)) tag
      ((h.1 48 (by decide)).trans ((f 48 (by decide)).trans numerator)) ((Nat.size_le_size h.2.choose_spec.2).trans dw) nw
    let z := paths.choose
    have back := paths.choose_spec.choose_spec
    have actual := Draw.decode a b z back.2.2.2.1 back.2.2.2.2
    have same := (f.mono (show Retention.seedWrites ⊆ writes from Finset.subset_union_left.trans Finset.subset_union_left)).trans
      ((h.1.mono (show coreWrites ⊆ writes from Finset.subset_union_right.trans Finset.subset_union_left)).trans
        (back.2.2.1.mono Finset.subset_union_right))
    let endp : Memory → Prop := fun z => SameOutside writes m z ∧ z 3 = Retention.flag (Draw.read z) ∧ z 66 = Retention.stop (Draw.read z)
    have post : endp z := ⟨same,actual.symm ▸ back.2.2.2.1,actual.symm ▸ back.2.2.2.2⟩
    let e := Prime.Execution.deterministic (back.1.seq (Steps.skip w z)) Draw.read endp post (Sampler.decision a (v 123)) (tag.symm ▸ actual)
    exact e.weaken (by simpa using back.2.1) (fun _ h => h)
  let connected := draw.seq (g := fun z => PMF.pure (Sampler.decision a z)) next
  have law : (CoordinateDraw.model ((q a.n).den,attempts a.n a.S)).value.bind (fun z => PMF.pure (Sampler.decision a z)) =
      (bernoulli (q a.n) (attempts a.n a.S)).value := Sampler.decision_law a
  rw [law] at connected
  let endp : Memory → Prop := fun z => SameOutside writes m z ∧ z 3 = Retention.flag (Draw.read z) ∧ z 66 = Retention.stop (Draw.read z)
  let path := first.seq (g := fun _ => (bernoulli (q a.n) (attempts a.n a.S)).value) (endp := endp)
    (fun v (eq : v = u) => eq.symm ▸ connected)
  have fee : 17+(CoordinateDraw.ops (q a.n).den (attempts a.n a.S)+10) = Draw.bound a := by unfold Draw.bound; omega
  simpa [fee,endp,Machine.retention,Machine.chain] using path

end LinftySVP.Layered.Main.Impl.Merge.DrawPinned
