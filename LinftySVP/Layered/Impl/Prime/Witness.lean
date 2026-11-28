import LinftySVP.Layered.Impl.Prime.Sample
import LinftySVP.Layered.Impl.Prime.Bounds

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Model Kit Prepare

def timeout : Text := block [.const 14 (-3),.const 11 0,.const 13 0,.const 27 0]
private def nextWitness : Text := .ifPos 27 .skip (.atom (.const 13 0))
def finishWitness : Text := .ifPos 33 (.seq (move 21 33) (.seq strongCode nextWitness)) timeout
def witness : Text := .seq (.atom (.sub 13 13 3)) (.seq sample finishWitness)

def witnessCells : Finset ℕ := strongCells ∪ sampleCells ∪ {11,13,14,21}
def readVote (m : Memory) : Answer Bool :=
  if m 14 = -3 then .error .random else .ok (decide (0 < m 27))

def vote (p : ℕ) : Answer ℕ → Answer Bool
  | .error e => .error e
  | .ok a => .ok (strongBase p (a+1))

/-- A failed base leaves the candidate loop live. A sampler timeout kills it
and records the random tag, irrespective of its previous candidate count. -/
def voteState (left : ℤ) (rounds : ℕ) (y : Answer Bool) (m : Memory) : Prop :=
  match y with
  | .ok b => m 14 = -1 ∧ m 11 = left ∧ m 13 = (if b then (rounds : ℤ) else 0) ∧ m 27 = flag b
  | .error .random => m 14 = -3 ∧ m 11 = 0 ∧ m 13 = 0 ∧ m 27 = 0
  | _ => False

private theorem read_vote {left rounds y m} (hc : voteState left rounds y m) : readVote m = y := by
  cases y with
  | error e => cases e <;> first | contradiction | simp [readVote,hc.1]
  | ok b => cases b <;> simp [readVote,hc.1,hc.2.2.2,flag]

private theorem voted {w : Window} (p a k : ℕ) (left : ℤ) (v : Memory)
    (sp : ResidueSpace w p) (basePos : 0 < a) (baseLt : a < p)
    (one : v 3 = 1) (two : v 4 = 2) (zero : v 5 = 0) (cand : v 20 = p) (base : v 33 = a)
    (tag : v 14 = -1) (trials : v 11 = left) (count : v 13 = k) :
    ∃ u j, Steps w finishWitness v u j ∧ j ≤ strongSteps p+8 ∧ SameOutside witnessCells v u ∧
      voteState left k (.ok (strongBase p a)) u := by
  have room : 256 < w.hi := sp.bank
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := by change 1 ≤ _; simp [Window.env]
  have aw : bits (a : ℤ) ≤ (w.env 0).width :=
    (cast_bits_le (baseLt.le.trans (Nat.le_mul_of_pos_right p (by have := sp.large; omega)))).trans sp.product
  let z := v.update 21 (a : ℤ)
  have transfer : Steps w (move 21 33) v z 1 := by
    simpa [move,z,Named.Op.lower,bank,Op.eval,base,zero] using (Steps.atom (w := w) (m := v)
      (.add 21 33 5) (by intro d; simp [Named.Op.lower])
      (by have aw' : addressBits a ≤ _ := aw
          simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,base,zero,aw',w0]; omega))
  have kz : SameOutside witnessCells v z := (SameOutside.refl _ v).update (by decide) _
  obtain ⟨q,run,fr,passed⟩ := strong_path sp a z baseLt
    (by simp [z,Finsupp.update_apply,one]) (by simp [z,Finsupp.update_apply,two])
    (by simp [z,Finsupp.update_apply,cand]) (by simp [z])
  have keep : SameOutside witnessCells v q := kz.trans (fr.mono (by decide))
  have same (i : ℕ) (h : i ∉ strongCells) (h' : i ≠ 21) : q i = v i :=
    (fr i h).trans (by simp [z,Finsupp.update_apply,h'])
  have qt := (same 14 (by decide) (by decide)).trans tag
  have ql := (same 11 (by decide) (by decide)).trans trials
  have guard : 0 < v 33 := by omega
  cases pf : strongBase p a with
  | false =>
    rw [pf] at passed; change q 27 = 0 at passed
    have cut := Steps.atom (w := w) (m := q) (.const (13 : Fin 256) 0) (by intro d; simp [Named.Op.lower])
      (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,w0]; omega)
    have stop := Steps.ifFalse (r := (27 : Fin 256)) (a := .skip) (m := q) (by change ¬0 < q 27; omega)
      sp.bank (passed ▸ w0) cut
    have code := Steps.ifTrue (r := (33 : Fin 256)) (b := timeout) guard sp.bank (base ▸ aw)
      (transfer.seq (run.seq stop))
    refine ⟨_,_,code,by omega,(keep.update (a := 13) (by decide) 0).update (by decide) 1,?_⟩
    exact ⟨by simp [show ctl = 256 from rfl,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,qt],
      by simp [show ctl = 256 from rfl,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ql],
      by simp [show ctl = 256 from rfl,Named.Op.lower,bank,Op.eval,Finsupp.update_apply],
      by simp [show ctl = 256 from rfl,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,passed,flag]⟩
  | true =>
    rw [pf] at passed; change q 27 = 1 at passed
    have go := Steps.ifTrue (r := (27 : Fin 256)) (b := .atom (.const 13 0)) (m := q)
      (by change 0 < q 27; omega) sp.bank (passed ▸ w1) (Steps.skip w q)
    have code := Steps.ifTrue (r := (33 : Fin 256)) (b := timeout) guard sp.bank (base ▸ aw)
      (transfer.seq (run.seq go))
    exact ⟨_,_,code,by omega,keep,qt,ql,((same 13 (by decide) (by decide)).trans count),passed⟩

private theorem timedOut {w : Window} {p k : ℕ} (left : ℤ) (v : Memory) (sp : ResidueSpace w p)
    (empty : v 33 = 0) :
    ∃ u j, Steps w finishWitness v u j ∧ j ≤ strongSteps p+8 ∧ SameOutside witnessCells v u ∧
      voteState left k (.error .random) u := by
  let ops : Ops := [.const 14 (-3),.const 11 0,.const 13 0,.const 27 0]
  have room : 256 < w.hi := sp.bank
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w3 : bits (-3 : ℤ) ≤ (w.env 0).width := by change 2 ≤ _; simp [Window.env]
  have safe : safeBlock w ops v := by
    simp [ops,safeBlock,safeOp, Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,w0,w3]; omega
  have run := Steps.ifFalse (r := (33 : Fin 256)) (a := .seq (move 21 33) (.seq strongCode nextWitness))
    (m := v) (by change ¬0 < v 33; omega) sp.bank (empty ▸ w0) (Steps.block ops safe)
  have keep : SameOutside witnessCells v (evalBlock ops v) :=
    evalBlock_frame (ops := ops) (by simp [ops,writesIn,Named.Op.lower,bank,Op.writeAddress,witnessCells,strongCells])
  exact ⟨_,7,run,by omega,keep.update (by decide) 1,by
    simp [voteState,ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl = 256 from rfl]⟩

def witnessBound (p r : ℕ) := 1+(sampleBound (p-1) r+(strongSteps p+8))

/-- The physical round, including the pre-decrement, width scan, draw,
square-and-multiply, and early exit on the first rejecting base. -/
def witness_execution {w p r k} (sp : ResidueSpace w p) (x : Memory)
    (hx : SamplerInput (p-1) r x) (cand : x 20 = p) (tag : x 14 = -1) (count : x 13 = ((k+1 : ℕ) : ℤ))
    (kw : bits ((k+1 : ℕ) : ℤ) ≤ (w.env 0).width)
    (width : (Draw.params (p-1) r (by have := sp.large; omega) 0).W ≤ (w.env 0).width) :
    Execution w witness x (witnessBound p r) ((uniform (p-1) r).value.map (vote p)) readVote
      (fun u => SameOutside witnessCells x u ∧ voteState (x 11) k (readVote u) u) := by
  have room : 256 < w.hi := sp.bank
  have pos : 0 < p-1 := by have := sp.large; omega
  have wt : bits ((p-1 : ℕ) : ℤ) ≤ (w.env 0).width :=
    (cast_bits_le ((Nat.sub_le ..).trans (Nat.le_mul_of_pos_right p (by omega)))).trans sp.product
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := by change 1 ≤ _; simp [Window.env]
  let y := x.update 13 (k : ℤ)
  have moveCount : Steps w (.atom (.sub 13 13 3)) x y 1 := by
    simpa [y,Named.Op.lower,bank,Op.eval,count,hx.one] using (Steps.atom (w := w) (m := x) (.sub 13 13 3)
      (by intro d; simp [Named.Op.lower]) (by
        have word : bits ((k : ℤ)+1) ≤ (w.env 0).width := kw
        simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,count,hx.one,word,w1]; omega))
  have input : SamplerInput (p-1) r y := by
    refine ⟨fun i => ?_,?_,?_,?_,?_,?_⟩
    · have ne : (Draw.slot i).val ≠ 13 := by cases i <;> decide
      simpa [y,Finsupp.update_apply,ne] using hx.bank i
    all_goals simp [y,Finsupp.update_apply,hx.modulus,hx.retries,hx.one,hx.two,hx.zero]
  let f := sample_execution pos w y input (by omega) wt width
  let next (v : Memory) (hv : SameOutside sampleCells y v ∧ (v 33 = 0 ∨ ∃ a < p-1, v 33 = (a : ℤ)+1)) :
      Execution w finishWitness v (strongSteps p+8) (PMF.pure (vote p (Draw.answer (p-1) (v 33)))) readVote
        (fun u => SameOutside witnessCells x u ∧ voteState (x 11) k (readVote u) u) := by
    have vkeep := ((SameOutside.refl witnessCells x).update (a := 13) (by decide) (k : ℤ)).trans
      (hv.1.mono (by decide : sampleCells ⊆ witnessCells))
    have same (i : ℕ) (hi : i ∉ sampleCells) (ne : i ≠ 13) : v i = x i :=
      (hv.1 i hi).trans (by simp [y,Finsupp.update_apply,ne])
    have vc : v 13 = k := (hv.1 13 (by decide)).trans (by simp [y])
    have traces : ∃ u j, Steps w finishWitness v u j ∧ j ≤ strongSteps p+8 ∧ SameOutside witnessCells v u ∧
        voteState (x 11) k (vote p (Draw.answer (p-1) (v 33))) u := by
      rcases hv.2 with off|⟨a,ha,yes⟩
      · simpa [Draw.answer,off,vote] using (timedOut (k := k) (x 11) v sp off)
      · have eqn : Draw.answer (p-1) (v 33) = .ok a := by
          simp only [Draw.answer,yes]; split <;> congr 1 <;> omega
        rw [eqn]; apply voted p (a+1) k (x 11) v sp (by omega) (by omega)
          ((same 3 (by decide) (by decide)).trans hx.one) ((same 4 (by decide) (by decide)).trans hx.two)
          ((same 5 (by decide) (by decide)).trans hx.zero) ((same 20 (by decide) (by decide)).trans cand)
          (by simpa using yes) ((same 14 (by decide) (by decide)).trans tag) (same 11 (by decide) (by decide)) vc
    let u := traces.choose
    have path := traces.choose_spec.choose_spec
    have obs := read_vote path.2.2.2
    exact (Execution.deterministic path.1 readVote (· = u) rfl _ obs).weaken path.2.1 fun z eqn => by
      subst z
      exact ⟨vkeep.trans path.2.2.1,by rw [obs]; exact path.2.2.2⟩
  let joined := f.seq (g := fun b => PMF.pure (vote p b)) next
  let first := Execution.deterministic moveCount (fun _ => ()) (· = y) rfl () rfl
  let result := first.seq (g := fun _ => ((uniform (p-1) r).value.map (vote p)))
    (fun z hz => by subst z; exact joined)
  simpa only [PMF.pure_bind,witness,witnessBound] using result

end LinftySVP.Layered.Main.Impl.Prime
