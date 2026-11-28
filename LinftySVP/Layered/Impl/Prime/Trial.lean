import LinftySVP.Layered.Impl.Prime.SearchBounds

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Model Kit Prepare

private def tryCandidate : Ops := [.sub 20 33 3,.add 20 10 20]
private def acceptCandidate : Text := .ifPos 27 (block [.const 14 0,.const 11 0]) .skip
private def candidateTest : Text := .seq (block tryCandidate) (.seq test acceptCandidate)
private def trialStart : Ops := [.sub 11 11 3,.add 30 10 3]
def trial : Text := .seq (block trialStart) (.seq sample (.ifPos 33 candidateTest timeout))
def trialCells : Finset ℕ := testCells ∪ {20}

def readTrial (m : Memory) : Answer (Option ℕ) :=
  if m 14 = -3 then .error .random else if m 14 = 0 then .ok (some (m 20).toNat) else .ok none

def candidateResult (p : ℕ) : Answer Bool → Answer (Option ℕ)
  | .error e => .error e
  | .ok false => .ok none
  | .ok true => .ok (some p)

def afterDraw (n S Y R : ℕ) : Answer ℕ → PMF (Answer (Option ℕ))
  | .error e => PMF.pure (.error e)
  | .ok a => (primeTest n S (Y+a) R).value.map (candidateResult (Y+a))

def trialLaw (n S Y R : ℕ) := (uniform (Y+1) (attempts n S)).value.bind (afterDraw n S Y R)

def trialState (k : ℕ) (y : Answer (Option ℕ)) (m : Memory) : Prop :=
  match y with
  | .ok (some p) => m 11 = 0 ∧ m 14 = 0 ∧ m 20 = p
  | .ok none => m 11 = k ∧ m 14 = -1
  | .error .random => m 11 = 0 ∧ m 14 = -3
  | _ => False

private theorem trialRead {k y m} (h : trialState k y m) : readTrial m = y := by
  cases y with
  | error e => cases e <;> first | contradiction | simp [readTrial,h.2]
  | ok o =>
    cases o with
    | none => simp [readTrial,h.2]
    | some p => simp [readTrial,h.2.1,h.2.2]

local macro "trial_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) [trialStart,tryCandidate,evalBlock,safeBlock,safeOp,
    Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply, *] <;>
  (repeat' apply And.intro) <;> first | assumption | exact True.intro | omega | skip)

private theorem accept_path {w : Window} {p k : ℕ} {y : Answer Bool} (room : 257 ≤ w.hi) (x : Memory) (cand : x 20 = p)
    (res : testedState (k : ℤ) y x) :
    ∃ u j, Steps w acceptCandidate x u j ∧ j ≤ 5 ∧ SameOutside trialCells x u ∧
      trialState k (candidateResult p y) u := by
  have reg : ctl < w.hi := by change 256 < _; omega
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have no (flag : x 27 = 0) := Steps.ifFalse (r := (27 : Fin 256)) (a := block [.const 14 0,.const 11 0])
    (m := x) (by change ¬0 < x 27; omega) reg (flag ▸ w0) (Steps.skip w x)
  have same : SameOutside trialCells x (x.update ctl 1) := (SameOutside.refl _ x).update (by decide) 1
  cases y with
  | error e =>
    cases e <;> try contradiction
    exact ⟨_,3,no res.2.2,by decide,same,by
      simp [candidateResult,trialState,show ctl = 256 from rfl,Finsupp.update_apply,res.1,res.2.1]⟩
  | ok b =>
    cases b with
    | false => exact ⟨_,3,no res.2.2,by decide,same,by
        simp [candidateResult,trialState,show ctl = 256 from rfl,Finsupp.update_apply,res.1,res.2.1]⟩
    | true =>
      let ops : Ops := [.const 14 0,.const 11 0]
      have f := Steps.block (m := x) (w := w) ops (by unfold ops; trial_eval)
      have hasFlag : x 27 = 1 := res.2.2
      have branch := Steps.ifTrue (r := (27 : Fin 256)) (b := .skip) (m := x)
        (by change 0 < x 27; omega) reg (hasFlag ▸ (by (change 1 ≤ _; simp [Window.env]))) f
      exact ⟨_,3,branch,by decide,evalBlock_frame (ops := ops) (by
        simp [writesIn,ops,Named.Op.lower,bank,Op.writeAddress]; decide),by
        simp [candidateResult,trialState,ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,cand]⟩

private def candidate_exec {w n S Y R T} (l : SearchLimits w n S Y R T) (a k : ℕ) (ha : a < Y+1)
    (x : Memory) (regs : BaseRegs (attempts n S) x) (endpoint : x 10 = Y)
    (rounds : x 12 = R) (tag : x 14 = -1) (left : x 11 = k) (sampled : x 33 = (a : ℤ)+1) :
    Execution w candidateTest x (2+(SearchLimits.testMax l.bits (attempts n S) R+5))
      (afterDraw n S Y R (.ok a)) readTrial
      (fun u => SameOutside trialCells x u ∧ trialState k (readTrial u) u) := by
  let p := Y+a
  have eqp : p ≤ 2*Y := by dsimp [p]; omega
  have low := l.lower
  have large : 1 < p := by dsimp [p]; omega
  have wp := l.word Y (by omega)
  have wa := l.word a (by omega)
  have wz : bits ((a : ℤ)+1) ≤ (w.env 0).width := l.word (a+1) (by omega)
  have wP : addressBits Y ≤ _ := wp
  have wA : addressBits a ≤ _ := wa
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := by change 1 ≤ _; simp [Window.env]
  have room := l.bankRoom
  have one := regs.one
  let v := evalBlock tryCandidate x
  have path := Steps.block (w := w) (m := x) tryCandidate (by trial_eval)
  have keep : SameOutside ({20}:Finset ℕ) x v := evalBlock_frame (ops := tryCandidate) (by
    simp [writesIn,tryCandidate,Named.Op.lower,bank,Op.writeAddress])
  have cv : v 20 = p := by dsimp [v,p]; trial_eval
  have regV : BaseRegs (attempts n S) v := ⟨fun i => (keep _ (by cases i <;> decide)).trans (regs.bank i),
    (keep _ (by decide)).trans regs.retries,(keep _ (by decide)).trans regs.one,
    (keep _ (by decide)).trans regs.two,(keep _ (by decide)).trans regs.zero⟩
  let tst := test_execution (l.residue p large eqp) n S R v regV cv ((keep _ (by decide)).trans tag)
    ((keep _ (by decide)).trans rounds) l.rounds (l.draw (p-1) (by omega) (by omega))
  let f := tst.weaken (SearchLimits.test_le large (l.size p eqp)) (fun _ h => h)
  let next (u : Memory) (hu : SameOutside testCells v u ∧ testedState (v 11) (readVote u) u) :
      Execution w acceptCandidate u 5 (PMF.pure (candidateResult p (readVote u))) readTrial
        (fun z => SameOutside trialCells x z ∧ trialState k (readTrial z) z) := by
    have reach : v 11 = k := (keep _ (by decide)).trans left
    have cs := accept_path room u ((hu.1 20 (by decide)).trans cv) (reach ▸ hu.2)
    let z := cs.choose
    have ret := cs.choose_spec.choose_spec
    have obs := trialRead ret.2.2.2
    exact (Execution.deterministic ret.1 readTrial (· = z) rfl _ obs).weaken ret.2.1 fun z' hz => by
      subst z'
      exact ⟨((keep.mono (by decide : ({20}:Finset ℕ) ⊆ trialCells)).trans (hu.1.mono (by decide))).trans ret.2.2.1,
        by rw [obs]; exact ret.2.2.2⟩
  exact Execution.before path (f.seq (g := fun b => PMF.pure (candidateResult p b)) next)

private theorem candidate_timeout {w : Window} (x : Memory) (room : 257 ≤ w.hi) (off : x 33 = 0) (k : ℕ) :
    ∃ u, Steps w (.ifPos 33 candidateTest timeout) x u 7 ∧ SameOutside trialCells x u ∧
      trialState k (.error .random) u := by
  let ops : Ops := [.const 14 (-3),.const 11 0,.const 13 0,.const 27 0]
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w3 : bits (-3 : ℤ) ≤ (w.env 0).width := by change 2 ≤ _; simp [Window.env]
  have path := Steps.block (w := w) (m := x) ops (by unfold ops; trial_eval)
  have keep : SameOutside trialCells x (evalBlock ops x) := evalBlock_frame (ops := ops) (by
    simp [writesIn,ops,Named.Op.lower,bank,Op.writeAddress]; decide)
  have arm := Steps.ifFalse (r := (33 : Fin 256)) (a := candidateTest) (m := x)
    (by change ¬0 < x 33; omega) (by change 256 < _; omega) (off ▸ w0) path
  exact ⟨_,arm,keep.update (by decide) 1,by simp [trialState,ops,evalBlock,Named.Op.lower,bank,Op.eval,
    Finsupp.update_apply,show ctl = 256 from rfl]⟩

private theorem draw_digit {m a : ℕ} (ha : a < m) : Draw.answer m ((a : ℤ)+1) = .ok a := by
  simp only [Draw.answer]; split <;> congr 1 <;> omega

def trial_execution {w n S Y R T} (l : SearchLimits w n S Y R T) (k : ℕ) (hk : k+1 ≤ T) (x : Memory)
    (regs : BaseRegs (attempts n S) x) (endpoint : x 10 = Y) (rounds : x 12 = R)
    (tag : x 14 = -1) (left : x 11 = ((k+1 : ℕ) : ℤ)) :
    Execution w trial x (SearchLimits.trialMax l.bits (attempts n S) R) (trialLaw n S Y R)
      readTrial (fun z => SameOutside trialCells x z ∧ trialState k (readTrial z) z) := by
  have room := l.bankRoom
  have low := l.lower
  have wt := (cast_bits_le hk).trans l.trials
  have wT : bits ((k : ℤ)+1) ≤ (w.env 0).width := wt
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := by change 1 ≤ _; simp [Window.env]
  have wY : addressBits Y ≤ _ := l.word Y (by omega)
  have one := regs.one
  let y := evalBlock trialStart x
  have start := Steps.block (w := w) (m := x) trialStart (by trial_eval)
  have fy : SameOutside ({11,30}:Finset ℕ) x y := evalBlock_frame (ops := trialStart) (by
    simp [writesIn,trialStart,Named.Op.lower,bank,Op.writeAddress])
  have input : SamplerInput (Y+1) (attempts n S) y := by
    exact ⟨fun i => (fy _ (by cases i <;> decide)).trans (regs.bank i),(by dsimp [y]; trial_eval),
      (fy _ (by decide)).trans regs.retries,(fy _ (by decide)).trans regs.one,(fy _ (by decide)).trans regs.two,
      (fy _ (by decide)).trans regs.zero⟩
  have cy : y 11 = k := by dsimp [y]; trial_eval
  have bd : Y+1 ≤ 2*Y := by omega
  let draw := sample_execution (Nat.succ_pos Y) w y input room (l.word (Y+1) bd) (l.draw _ (by omega) bd)
  let f := draw.weaken (SearchLimits.sample_le (l.size _ bd)) (fun _ h => h)
  let max := SearchLimits.testMax l.bits (attempts n S) R
  let next (v : Memory) (hv : SameOutside sampleCells y v ∧ (v 33 = 0 ∨ ∃ a < Y+1, v 33 = (a : ℤ)+1)) :
      Execution w (.ifPos 33 candidateTest timeout) v (1+(2+(max+5))+7) (afterDraw n S Y R (Draw.answer (Y+1) (v 33)))
        readTrial (fun u => SameOutside trialCells x u ∧ trialState k (readTrial u) u) := by
    have startFrame : SameOutside trialCells x v := (fy.mono (by decide)).trans (hv.1.mono (by decide))
    by_cases off : v 33 = 0
    · have cs := candidate_timeout v room off k
      let u := cs.choose
      have ret := cs.choose_spec
      have obs := trialRead ret.2.2
      simp only [Draw.answer,off,lt_self_iff_false,false_and,ite_false,afterDraw]
      exact (Execution.deterministic ret.1 readTrial (· = u) rfl _ obs).weaken (by omega) fun u' eqn => by
        subst u'; exact ⟨startFrame.trans ret.2.1,by rw [obs]; exact ret.2.2⟩
    · let a := (hv.2.resolve_left off).choose
      have aSpec := (hv.2.resolve_left off).choose_spec
      have base : BaseRegs (attempts n S) v := ⟨
        fun i => (startFrame _ (by cases i <;> decide)).trans (regs.bank i),
        (startFrame _ (by decide)).trans regs.retries,(startFrame _ (by decide)).trans regs.one,
        (startFrame _ (by decide)).trans regs.two,(startFrame _ (by decide)).trans regs.zero⟩
      have vl : v 11 = k := (hv.1 _ (by decide)).trans cy
      let sub := candidate_exec l a k aSpec.1 v base ((startFrame _ (by decide)).trans endpoint)
        ((startFrame _ (by decide)).trans rounds) ((hv.1 _ (by decide)).trans ((fy _ (by decide)).trans tag)) vl aSpec.2
      have vv : bits (v 33) ≤ (w.env 0).width := by rw [aSpec.2]; exact l.word (a+1) (by have := aSpec.1; omega)
      have branch := Execution.ifTrue 33 (by change 0 < v 33; have := aSpec.2; omega)
        (by change 256 < _; omega) vv sub timeout
      have eqn := (congrArg (Draw.answer (Y+1)) aSpec.2).trans (draw_digit aSpec.1)
      rw [eqn]
      exact branch.weaken (by dsimp [max]; omega) fun u hu => ⟨startFrame.trans hu.1,hu.2⟩
  have joined := f.seq (g := afterDraw n S Y R) next
  exact (Execution.before start joined).weaken (by dsimp [max,SearchLimits.trialMax,trialStart]; omega) (fun _ => id)

end LinftySVP.Layered.Main.Impl.Prime
