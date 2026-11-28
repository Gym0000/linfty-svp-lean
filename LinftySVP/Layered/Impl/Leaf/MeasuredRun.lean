import LinftySVP.Layered.Impl.Leaf.Returning
import LinftySVP.Layered.Impl.Leaf.MeasuredStart
import LinftySVP.Layered.Impl.Leaf.MeasuredProposal

/-! For a reduction satisfying the geometric specification, the fixed
leaf text admits a measured stopping bound on the same physical entry. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.MeasuredRun

open Algorithm Structured Model Kit Workspace LoopState LoopRun
open Returning (start final endBound end_path)
open private LoopRun.advanceOne from LinftySVP.Layered.Impl.Leaf.LoopRun
open scoped Classical

variable {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}

def cycle (d : GridData a.n) := MeasuredProposal.fuel d+Advance.bound a.n

def fuel (d : GridData a.n) :=
  MeasuredStart.fuel d+1+(⌈proposals d⌉₊*(cycle d+3)+3+endBound d)

private theorem begin_path {r : Reduction} {m : Memory} (x : View a w d c)
    (entry : PacketData w x.req.payload m) (node : NodeAt r a d 0 c) (spec : ReductionSpec r) (words : x.req.widthOK) :
    ∃ u k, Steps w start m u k ∧ k ≤ MeasuredStart.fuel d+1 ∧ SamplerCache.Widths a d ∧
      Represented x ⌈proposals d⌉₊ [] (.ok []) u ∧ SameOutside (footprint w) m u := by
  obtain ⟨v,k,ready,kb,frame,data,wide,left,zero⟩ := MeasuredStart.path x entry node spec words
  have top := x.child_room
  have lo := x.child.above
  have safe : safeOp w v ((Named.Op.const (5 : Fin 256) 0).lower bank 0) := by
    simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,show bits (0:ℤ) = 0 from rfl]
    omega
  let u := v.update 5 0
  have set : Steps w (.atom (.const 5 0)) v u 1 :=
    Steps.atom _ (by intro q h; cases h) safe
  have next : SameOutside ({5} : Finset ℕ) v u := (SameOutside.refl _ _).update (by simp) 0
  have live : Live x ⌈proposals d⌉₊ [] v := ⟨data,left,zero,Nat.zero_le _,by intro i hi; simp [LoopState.words] at hi⟩
  have stored : Represented x ⌈proposals d⌉₊ [] (.ok []) u := by
    refine ⟨LoopState.keep_regs live next (by decide) (by decide),?_,?_,?_,?_,le_rfl,?_,?_⟩
    · change (v.update 5 0) 5 = (0:ℤ)
      simp only [Finsupp.update_apply,ite_true]
    · intro ys eq; exact (Except.ok.inj eq).symm
    · intro e impossible; cases impossible
    · intro e impossible; cases impossible
    · change 0+⌈proposals d⌉₊ ≤ _
      exact (Nat.zero_add _).le
    · intro z hz; cases hz
  exact ⟨u,k+1,ready.seq set,by omega,wide,stored,frame.trans
    (next.mono ((by decide : ({5} : Finset ℕ) ⊆ Finset.range 258).trans Finset.subset_union_left))⟩

private def iteration (s : Image) (inst : KnownLimit.Installed s) (x : View a w d c)
    {r : Reduction} (node : NodeAt r a d 0 c) (spec : ReductionSpec r) (word : x.req.widthOK) (width : SamplerCache.Widths a d)
    {j : ℕ} {xs : List (Vec a.n)} {m : Memory} {ans : Answer (List (Vec a.n))}
    (entry : Represented x j xs ans m) (pos : 0 < j) :
    Prime.Execution w (body s) m (cycle d) (appendStep a.S d c xs).value (decode x)
      (fun v => Represented x (Advance.remaining j (decode x v)) (Advance.retained xs (decode x v)) (decode x v) v ∧
        SameOutside (footprint w) m v) := by
  have cap := entry.bound.trans (count_lt_listCap node).le
  let stage := MeasuredProposal.execute x entry.live width node spec word cap
  have value : (appendStep a.S d c xs).value =
      (decision a.S d c).value.bind (fun z => PMF.pure (Advance.result xs z)) := by
    rw [appendStep_decision,value_mapC]
    rfl
  let run := stage.seq (g := fun z => PMF.pure (Advance.result xs z))
    (fun u h => LoopRun.advanceOne s inst x entry pos cap h.1 h.2.1 h.2.2.1 h.2.2.2)
  rw [value]
  simpa only [body,propose,cycle] using run

private def program (s : Image) (inst : KnownLimit.Installed s) (x : View a w d c) (m₀ : Memory)
    {r : Reduction} (node : NodeAt r a d 0 c) (spec : ReductionSpec r)
    (word : x.req.widthOK) (width : SamplerCache.Widths a d) :
    LoopLaw.Program a.S d c w (body s) (cycle d) where
  inv := Invariant x m₀
  current := decode x
  read_live := (LoopRun.program s inst x m₀ node word width).read_live
  phys m hin ys hy hp := by
    let j := hin.choose
    let xs := hin.choose_spec.choose
    let ans := hin.choose_spec.choose_spec.choose
    have input := hin.choose_spec.choose_spec.choose_spec
    have eq : ans = .ok ys := (read input.1).symm.trans hy
    have same := input.1.list ys eq
    subst ys
    have p : 0 < j := by have := input.1.live.counter; omega
    let part := iteration s inst x node spec word width input.1 p
    exact part.weaken le_rfl (fun v h => by
      let out := decode x v
      let saved := transfer h.1
      refine ⟨⟨_,_,out,saved,(input.2.trans h.2).update (Finset.mem_union_left _ (by decide)) 1⟩,
        read saved,?_⟩
      rw [saved.live.counter,input.1.live.counter,Int.toNat_natCast,Int.toNat_natCast]
      cases out <;> rfl)
  closed := (LoopRun.program s inst x m₀ node word width).closed
  room := (LoopRun.program s inst x m₀ node word width).room
  word := (LoopRun.program s inst x m₀ node word width).word

def execute (s : Image) (inst : Returning.Installed s) {m : Memory} (x : View a w d c)
    {r : Reduction} (input : PacketData w x.req.payload m)
    (node : NodeAt r a d 0 c) (spec : ReductionSpec r) (words : x.req.widthOK) :
    Prime.Execution w (Returning.code s) m (fuel d) (mapC (answerWords listWords) (leaf a.S d c)).value
      (readPacket w) (fun u => SameOutside (footprint w) m u ∧ PacketData w (readPacket w u) u) := by
  let begin := begin_path x input node spec words
  let v := begin.choose
  let k := begin.choose_spec.choose
  have first := begin.choose_spec.choose_spec
  let initial := first.2.2.2.1
  let pr := program s inst.limit x m node spec words first.2.2.1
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
    let trace := Returning.end_path x keep
    let u := trace.choose
    let j := trace.choose_spec.choose
    have h := trace.choose_spec.choose_spec
    have eq := packet_unique w _ u ⟨footprint w,h.2.2.2.packet⟩
    have frame := keep.choose_spec.choose_spec.choose_spec.2.trans h.2.2.1
    exact (Prime.Execution.deterministic h.1 _ _ ⟨frame,eq.symm ▸ h.2.2.2⟩ _ eq).weaken h.2.1
      (fun _ hs => hs)
  have flow := Prime.Execution.before first.1 (loop.seq (g := fun out => PMF.pure (answerWords listWords out)) last)
  rw [value_mapC,← law]
  exact flow.weaken (by unfold fuel; have := first.2.1; omega) (fun _ h => h)

end LinftySVP.Layered.Main.Impl.Leaf.MeasuredRun
