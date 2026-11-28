import LinftySVP.Layered.Impl.Prime.Rounds
import LinftySVP.Layered.Impl.Prime.Branch

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Model Kit

structure BaseRegs (r : ℕ) (m : Memory) : Prop where
  bank : bankReady m
  retries : m 32 = r
  one : m 3 = 1
  two : m 4 = 2
  zero : m 5 = 0

private def selectTest : Ops := [.sub 15 20 4,.emod 16 20 4,.mul 15 15 16]
private def initRounds : Ops := [.sub 30 20 3,.add 13 12 5,.const 27 1]
private def quick : Ops := [.sub 27 20 4,.mul 27 27 27,.add 27 27 3,.ediv 27 3 27]
private def oddCode : Text := .seq (block initRounds) (.whilePos 13 witness)

/-- The branch is positive exactly for odd p>2. The deterministic arm
returns 1/(1+(p-2)^2), including the p=2 boundary. -/
def test : Text := .seq (block selectTest) (.ifPos 15 oddCode (block quick))
def testCells : Finset ℕ := witnessCells ∪ {15,16,30}
def testBound (p r R : ℕ) := 10+R*(witnessBound p r+3)+3

def testedState (left : ℤ) (y : Answer Bool) (m : Memory) : Prop :=
  match y with
  | .ok b => m 14 = -1 ∧ m 11 = left ∧ m 27 = flag b
  | .error .random => m 14 = -3 ∧ m 11 = 0 ∧ m 27 = 0
  | _ => False

private theorem tested_of_vote {left j y m} (h : voteState left j y m) : testedState left y m := by
  cases y with
  | ok b => exact ⟨h.1,h.2.1,h.2.2.2⟩
  | error e => cases e <;> first | contradiction | exact ⟨h.1,h.2.1,h.2.2.2⟩

local macro "test_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) [selectTest,initRounds,quick,evalBlock,safeBlock,safeOp,
    Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply, *] <;>
  (repeat' apply And.intro) <;> first | assumption | exact True.intro | omega | skip)

private def odd_exec {w p} (sp : ResidueSpace w p) (n S R : ℕ) (x : Memory)
    (hx : BaseRegs (attempts n S) x) (cand : x 20 = p) (tag : x 14 = -1) (rounds : x 12 = R)
    (rw : bits (R : ℤ) ≤ (w.env 0).width)
    (width : (Draw.params (p-1) (attempts n S) (by have := sp.large; omega) 0).W ≤ (w.env 0).width) :
    Execution w oddCode x (3+(R*(witnessBound p (attempts n S)+3)+3)) (testRounds n S p R).value readVote
      (fun u => SameOutside testCells x u ∧ testedState (x 11) (readVote u) u) := by
  let v := evalBlock initRounds x
  have room : 256 < w.hi := sp.bank
  have wp : bits (p : ℤ) ≤ (w.env 0).width :=
    (cast_bits_le (Nat.le_mul_of_pos_right p (by have := sp.large; omega))).trans sp.product
  have wR : addressBits R ≤ _ := rw
  have wP : addressBits p ≤ _ := wp
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := by change 1 ≤ _; simp [Window.env]
  obtain ⟨br,tries,one,two,zero⟩ := hx
  have run := Steps.block (w := w) (m := x) initRounds (by test_eval)
  have frame : SameOutside ({30,13,27}:Finset ℕ) x v :=
    evalBlock_frame (ops := initRounds) (by simp [initRounds,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have input : SamplerInput (p-1) (attempts n S) v := by
    refine ⟨fun i => (frame _ (by cases i <;> decide)).trans (br i),?_,(frame _ (by decide)).trans tries,
      (frame _ (by decide)).trans one,(frame _ (by decide)).trans two,(frame _ (by decide)).trans zero⟩
    have := sp.large; dsimp [v]; test_eval
  let loop := rounds_execution sp n S R v input ((frame _ (by decide)).trans cand)
    ((frame _ (by decide)).trans tag) (by dsimp [v]; test_eval) (by dsimp [v]; test_eval) rw width
  let body := loop.weaken le_rfl (post := fun u => SameOutside testCells x u ∧ testedState (x 11) (readVote u) u)
    (fun u hu => ⟨(frame.mono (by decide)).trans (hu.1.mono (by decide)),by
      rw [← frame 11 (by decide)]; exact tested_of_vote hu.2⟩)
  exact Execution.before run body

private theorem select_path {w p} (sp : ResidueSpace w p) (x : Memory) (cand : x 20 = p) (two : x 4 = 2) :
    let v := evalBlock selectTest x
    Steps w (block selectTest) x v 3 ∧ SameOutside ({15,16}:Finset ℕ) x v ∧
      v 15 = ((p : ℤ)-2)*((p : ℤ)%2) := by
  have room : 256 < w.hi := sp.bank
  have large := sp.large
  have wp : addressBits p ≤ _ := (cast_bits_le (Nat.le_mul_of_pos_right p large.le)).trans sp.product
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := by change 2 ≤ _; simp [Window.env]
  have diff : ((p-2 : ℕ) : ℤ) = (p : ℤ)-2 := by omega
  have wd : bits ((p : ℤ)-2) ≤ _ := diff ▸ ((cast_bits_le (Nat.sub_le p 2)).trans wp)
  have wbit : bits ((p : ℤ)%2) ≤ (w.env 0).width := by
    rcases (show (p : ℤ)%2 = 0 ∨ (p : ℤ)%2 = 1 by omega) with eq|eq <;> rw [eq] <;>
      first | exact Nat.zero_le _ | (change 1 ≤ _; simp [Window.env])
  exact ⟨Steps.block _ (by test_eval),evalBlock_frame (ops := selectTest) (by
    simp [writesIn,selectTest,Named.Op.lower,bank,Op.writeAddress]),by test_eval⟩

private theorem quick_path {w p} (sp : ResidueSpace w p) (x : Memory) (hx : x 20 = p)
    (one : x 3 = 1) (two : x 4 = 2) :
    let v := evalBlock quick x
    Steps w (block quick) x v 4 ∧ SameOutside ({27}:Finset ℕ) x v ∧ v 27 = flag (decide (p=2)) := by
  have room : 256 < w.hi := sp.bank
  have large := sp.large
  have wp : addressBits p ≤ _ := (cast_bits_le (Nat.le_mul_of_pos_right p (by omega))).trans sp.product
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := by change 1 ≤ _; simp [Window.env]
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := by change 2 ≤ _; simp [Window.env]
  have diff : ((p-2 : ℕ) : ℤ) = (p : ℤ)-2 := by omega
  have wd : bits ((p : ℤ)-2) ≤ _ := diff ▸ ((cast_bits_le (Nat.sub_le p 2)).trans wp)
  have prod : (p-2)*(p-2) < p*p := Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
  have ww : bits (((p : ℤ)-2)*((p : ℤ)-2)) ≤ (w.env 0).width := by
    rw [← diff,← Nat.cast_mul]; exact (cast_bits_le prod.le).trans sp.product
  have wz : bits (((p : ℤ)-2)*((p : ℤ)-2)+1) ≤ (w.env 0).width := by
    rw [← diff,← Nat.cast_mul,← Nat.cast_add_one]; exact (cast_bits_le (show _+1 ≤ p*p from prod)).trans sp.product
  have bit : (1 : ℤ)/(((p : ℤ)-2)*((p : ℤ)-2)+1) = flag (decide (p=2)) := by
    by_cases eqn : p = 2
    · simp [eqn,flag]
    · simp [eqn,flag]; apply Int.ediv_eq_zero_of_lt <;> nlinarith [show (2:ℤ) < (p:ℤ) by omega]
  exact ⟨Steps.block _ (by test_eval),evalBlock_frame (ops := quick) (by
    simp [writesIn,quick,Named.Op.lower,bank,Op.writeAddress]),by test_eval⟩

def test_execution {w p} (sp : ResidueSpace w p) (n S R : ℕ) (x : Memory)
    (hx : BaseRegs (attempts n S) x) (cand : x 20 = p) (tag : x 14 = -1) (rounds : x 12 = R)
    (rw : bits (R : ℤ) ≤ (w.env 0).width)
    (width : (Draw.params (p-1) (attempts n S) (by have := sp.large; omega) 0).W ≤ (w.env 0).width) :
    Execution w test x (testBound p (attempts n S) R) (primeTest n S p R).value readVote
      (fun u => SameOutside testCells x u ∧ testedState (x 11) (readVote u) u) := by
  let v := evalBlock selectTest x
  obtain ⟨head,frame,testRead⟩ := select_path sp x cand hx.two
  have input : BaseRegs (attempts n S) v :=
    ⟨fun i => (frame _ (by cases i <;> decide)).trans (hx.bank i),(frame _ (by decide)).trans hx.retries,
      (frame _ (by decide)).trans hx.one,(frame _ (by decide)).trans hx.two,(frame _ (by decide)).trans hx.zero⟩
  have cv := (frame 20 (by decide)).trans cand
  have tv := (frame 14 (by decide)).trans tag
  have rv := (frame 12 (by decide)).trans rounds
  have large := sp.large
  have guard : v 15 = ((p : ℤ)-2)*((p : ℤ)%2) := testRead
  by_cases odd : 2 < p ∧ p%2 = 1
  · have bit : (p : ℤ)%2 = 1 := congrArg (fun z : ℕ => (z : ℤ)) odd.2
    have pos : 0 < v 15 := by rw [guard,bit,mul_one]; omega
    have word : bits (v 15) ≤ (w.env 0).width := by
      rw [guard,bit,mul_one,← show ((p-2 : ℕ) : ℤ) = (p : ℤ)-2 by omega]
      exact (cast_bits_le ((Nat.sub_le p 2).trans (Nat.le_mul_of_pos_right _ (by omega)))).trans sp.product
    let f := odd_exec sp n S R v input cv tv rv rw width
    let branch := Execution.ifTrue 15 pos sp.bank word f (block quick)
    have eqn : primeTest n S p R = testRounds n S p R := by
      simp [primeTest,show p ≠ 2 by omega,show ¬p < 2 by omega,odd.2]
    rw [eqn]
    exact (Execution.before head branch).weaken (by dsimp [testBound]; omega) fun u hu =>
      ⟨(frame.mono (by decide)).trans hu.1,by rw [← frame 11 (by decide)]; exact hu.2⟩
  · have g : v 15 = 0 := by
      rcases (show p=2 ∨ p%2=0 by omega) with eqn|even
      · simp [guard,eqn]
      · have b : (p : ℤ)%2 = 0 := congrArg (fun z : ℕ => (z : ℤ)) even; simp [guard,b]
    obtain ⟨quickRun,keep,bit⟩ := quick_path sp v cv input.one input.two
    have skipArm := Steps.ifFalse (r := (15 : Fin 256)) (a := oddCode) (m := v)
      (by change ¬0 < v 15; omega) sp.bank (g ▸ (show bits (0 : ℤ) ≤ _ from Nat.zero_le _)) quickRun
    let u := (evalBlock quick v).update ctl 1
    have final : u 27 = flag (decide (p=2)) := by simpa [u,show ctl = 256 from rfl,Finsupp.update_apply] using bit
    have f14 : u 14 = -1 := by simpa [u,show ctl = 256 from rfl,Finsupp.update_apply] using (keep 14 (by decide)).trans tv
    have f11 : u 11 = x 11 := by simpa [u,show ctl = 256 from rfl,Finsupp.update_apply] using
      (keep 11 (by decide)).trans (frame 11 (by decide))
    have obs : readVote u = .ok (decide (p=2)) := by
      by_cases isTwo : p=2 <;> simp [readVote,f14,final,flag,isTwo]
    have post : SameOutside testCells x u ∧ testedState (x 11) (readVote u) u :=
      ⟨((frame.mono (by decide)).trans (keep.mono (by decide))).update (by decide) 1,by rw [obs]; exact ⟨f14,f11,final⟩⟩
    have eqn : (primeTest n S p R).value = PMF.pure (.ok (decide (p=2))) := by
      by_cases pp : p=2 <;> simp [primeTest,pp,show p%2 = 0 by omega]
    rw [eqn]
    exact (Execution.deterministic (head.seq skipArm) readVote _ post _ obs).weaken (by
      change 3+(1+4+2) ≤ _; dsimp [testBound]; omega) (fun _ => id)

end LinftySVP.Layered.Main.Impl.Prime
