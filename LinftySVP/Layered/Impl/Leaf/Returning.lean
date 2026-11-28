import LinftySVP.Layered.Impl.Leaf.Bookends

/-! The start, loop and write-out share one original-entry returning law. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Returning

open Algorithm Structured Model Kit Workspace LoopState LoopRun
open scoped Classical

variable {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}

def execute (s : Image) (inst : Installed s) {m : Memory} (x : View a w d c)
    {r : Reduction} (input : PacketData w x.req.payload m)
    (node : NodeAt r a d 0 c) (words : x.req.widthOK) :
    Prime.Execution w (code s) m (bound d) (mapC (answerWords listWords) (leaf a.S d c)).value
      (readPacket w) (fun u => SameOutside (footprint w) m u ∧ PacketData w (readPacket w u) u) := by
  let begin := begin_path x input node words
  let v := begin.choose
  let k := begin.choose_spec.choose
  have first := begin.choose_spec.choose_spec
  let initial := first.2.2.2.1
  let pr := LoopRun.program s inst.limit x m node words first.2.2.1
  let entry : pr.inv v := ⟨_,[],.ok [],initial,first.2.2.2.2⟩
  have count : (v 4).toNat = ⌈proposals d⌉₊ := by rw [initial.live.counter,Int.toNat_natCast]
  let loop := pr.execute v entry ⌈proposals d⌉₊ count.le
  have law : (LoopLaw.remainder a.S d c (v 4).toNat (LoopRun.decode x v)).value = (leaf a.S d c).value := by
    rw [count,LoopRun.read initial]
    exact LoopLaw.remainder_leaf .. 
  let last (s : Memory) (keep : Invariant x m s) :
      Prime.Execution w final s (endBound d)
        (PMF.pure (answerWords listWords (LoopRun.decode x s))) (readPacket w)
        (fun u => SameOutside (footprint w) m u ∧ PacketData w (readPacket w u) u) := by
    let trace := end_path x keep
    let u := trace.choose
    let j := trace.choose_spec.choose
    have h := trace.choose_spec.choose_spec
    have eq := packet_unique w _ u ⟨footprint w,h.2.2.2.packet⟩
    have frame := keep.choose_spec.choose_spec.choose_spec.2.trans h.2.2.1
    exact (Prime.Execution.deterministic h.1 _ _ ⟨frame,eq.symm ▸ h.2.2.2⟩ _ eq).weaken h.2.1
      (fun _ hs => hs)
  have flow := Prime.Execution.before first.1 (loop.seq (g := fun out => PMF.pure (answerWords listWords out)) last)
  rw [value_mapC,← law]
  exact flow.weaken (by unfold bound; have := first.2.1; omega) (fun _ h => h)

end LinftySVP.Layered.Main.Impl.Leaf.Returning
