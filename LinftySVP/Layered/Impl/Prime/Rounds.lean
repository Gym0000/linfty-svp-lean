import LinftySVP.Layered.Impl.Prime.Iteration
import LinftySVP.Layered.Impl.Prime.Witness

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Model Kit

private def voteTail (n S p j : ℕ) : Answer Bool → PMF (Answer Bool)
  | .error e => PMF.pure (.error e)
  | .ok false => PMF.pure (.ok false)
  | .ok true => (testRounds n S p j).value

private theorem round_step (n S p j : ℕ) :
    ((uniform (p-1) (attempts n S)).value.map (vote p)).bind (voteTail n S p j) =
      (testRounds n S p (j+1)).value := by
  rw [PMF.bind_map]
  change _ = (andThen _ _).value
  rw [andThen,Comp.value_bind]
  apply bind_congr_support
  intro x _
  cases x with
  | error e => exact (Comp.value_pure _).symm
  | ok a =>
    simp only [Function.comp_apply,vote,Comp.value_pay]
    by_cases h : strongBase p (a+1) = true
    · simp [h,voteTail,testRounds]
    · simp [Bool.eq_false_iff.mpr h,voteTail]

private def baseFuture (n S p : ℕ) (m : Memory) : PMF (Answer Bool) :=
  if m 14 = -3 then PMF.pure (.error .random) else
  if m 27 = 0 then PMF.pure (.ok false) else (testRounds n S p (m 13).toNat).value

private structure RoundInv (x : Memory) (R : ℕ) (m : Memory) : Prop where
  frame : SameOutside witnessCells x m
  nonneg : 0 ≤ m 13
  left : (m 13).toNat ≤ R
  status : (m 14 = -1 ∧ m 11 = x 11 ∧ (m 27 = 1 ∨ (m 27 = 0 ∧ m 13 = 0))) ∨
    (m 14 = -3 ∧ m 11 = 0 ∧ m 27 = 0 ∧ m 13 = 0)

private theorem RoundInv.active {x R m} (h : RoundInv x R m) (pos : 0 < m 13) :
    m 14 = -1 ∧ m 11 = x 11 ∧ m 27 = 1 := by
  rcases h.status with ⟨a,b,c|c⟩|off
  · exact ⟨a,b,c⟩
  · omega
  · omega

private def basePost (x : Memory) (v : Memory) :=
  SameOutside witnessCells x v ∧ voteState (x 11) 0 (readVote v) v

private theorem RoundInv.done {n S p x R m} (h : RoundInv x R m) (off : ¬0 < m 13) :
    let v := m.update ctl 1
    basePost x v ∧ baseFuture n S p m = PMF.pure (readVote v) := by
  have z : m 13 = 0 := by have := h.nonneg; omega
  have keep := h.frame.update (by decide : ctl ∈ witnessCells) 1
  change SameOutside witnessCells x (m.update 256 1) at keep
  rcases h.status with ⟨tag,left,passed|⟨failed,_⟩⟩|⟨tag,left,failed,_⟩
  all_goals
    simp [basePost,baseFuture,voteState,readVote,flag,show ctl = 256 from rfl,Finsupp.update_apply,
      *,testRounds,testDraws]

private theorem RoundInv.more {n S p x R m v} (h : RoundInv x R m) (pos : 0 < m 13)
    (frame : SameOutside witnessCells m v) (out : voteState (m 11) ((m 13).toNat-1) (readVote v) v) :
    let u := v.update ctl 1
    RoundInv x R u ∧ (u 13).toNat < (m 13).toNat ∧
      baseFuture n S p u = voteTail n S p ((m 13).toNat-1) (readVote v) := by
  have same := (h.frame.trans frame).update (by decide : ctl ∈ witnessCells) 1
  have left := h.left
  have active := h.active pos
  cases hy : readVote v with
  | error e =>
    rw [hy] at out
    cases e <;> try contradiction
    obtain ⟨tag,outer,count,flag⟩ := out
    exact ⟨⟨same,by simp [show ctl = 256 from rfl,Finsupp.update_apply,count],
      by simp [show ctl = 256 from rfl,Finsupp.update_apply,count],Or.inr (by
        simp [show ctl = 256 from rfl,Finsupp.update_apply,tag,outer,count,flag])⟩,
      by simp [show ctl = 256 from rfl,Finsupp.update_apply,count]; omega,
      by simp [baseFuture,voteTail,show ctl = 256 from rfl,Finsupp.update_apply,tag]⟩
  | ok b =>
    rw [hy] at out
    obtain ⟨tag,outer,count,passed⟩ := out
    have outEq := outer.trans active.2.1
    cases b <;> simp [flag] at count passed
    all_goals
      refine ⟨⟨same,?_,?_,Or.inl ⟨?_,?_,?_⟩⟩,?_,?_⟩ <;>
        simp [show ctl = 256 from rfl,Finsupp.update_apply,tag,outEq,count,passed,baseFuture,voteTail] <;> omega

private def baseIteration {w p} (sp : ResidueSpace w p) (n S R : ℕ) (x : Memory)
    (hx : SamplerInput (p-1) (attempts n S) x) (cand : x 20 = p)
    (rw : bits (R : ℤ) ≤ (w.env 0).width)
    (width : (Draw.params (p-1) (attempts n S) (by have := sp.large; omega) 0).W ≤ (w.env 0).width) :
    Iteration (Answer Bool) (Answer Bool) w 13 witness (witnessBound p (attempts n S)) where
  inv := RoundInv x R
  outcome _ := (uniform (p-1) (attempts n S)).value.map (vote p)
  read := readVote
  bodyPost m v := SameOutside witnessCells m v ∧ voteState (m 11) ((m 13).toNat-1) (readVote v) v
  body m h pos := by
    have positive : 0 < m 13 := pos
    have val : m 13 = (((m 13).toNat-1+1 : ℕ) : ℤ) := by omega
    have count : (m 13).toNat-1+1 ≤ R := by have := h.left; omega
    have input : SamplerInput (p-1) (attempts n S) m := by
      refine ⟨fun i => ?_,(h.frame 30 (by decide)).trans hx.modulus,(h.frame 32 (by decide)).trans hx.retries,
        (h.frame 3 (by decide)).trans hx.one,(h.frame 4 (by decide)).trans hx.two,(h.frame 5 (by decide)).trans hx.zero⟩
      exact (h.frame _ (by cases i <;> decide)).trans (hx.bank i)
    exact witness_execution sp m input ((h.frame 20 (by decide)).trans cand) (h.active positive).1 val
      ((cast_bits_le count).trans rw) width
  final := baseFuture n S p
  decode := readVote
  post := basePost x
  resume m := voteTail n S p ((m 13).toNat-1)
  progress _ h pos _ hv := h.more pos hv.1 hv.2
  advance m h pos := by
    obtain ⟨tag,_,passed⟩ := h.active pos
    have good : 0 < m 13 := pos
    have tail : (m 13).toNat-1+1 = (m 13).toNat := by omega
    simpa [baseFuture,tag,passed,tail] using round_step n S p ((m 13).toNat-1)
  stop _ h off := h.done off
  bankRoom := sp.bank
  word m h := by
    change bits (m 13) ≤ _
    have eqn : (((m 13).toNat : ℕ) : ℤ) = m 13 := Int.toNat_of_nonneg h.nonneg
    exact eqn ▸ ((cast_bits_le h.left).trans rw)

/-- Every MR base draw runs against the previous call's returned memory.
The machine law includes first witness rejection and finite-sampler timeout. -/
def rounds_execution {w p} (sp : ResidueSpace w p) (n S R : ℕ) (x : Memory)
    (hx : SamplerInput (p-1) (attempts n S) x) (cand : x 20 = p)
    (tag : x 14 = -1) (start : x 27 = 1) (count : x 13 = R)
    (rw : bits (R : ℤ) ≤ (w.env 0).width)
    (width : (Draw.params (p-1) (attempts n S) (by have := sp.large; omega) 0).W ≤ (w.env 0).width) :
    Execution w (.whilePos 13 witness) x (R*(witnessBound p (attempts n S)+3)+3)
      (testRounds n S p R).value readVote (basePost x) := by
  let d := baseIteration sp n S R x hx cand rw width
  have inv : RoundInv x R x := ⟨SameOutside.refl _ _,by omega,by omega,Or.inl ⟨tag,rfl,Or.inl start⟩⟩
  have enough : (x 13).toNat ≤ R := by omega
  have result := d.execute x inv R enough
  change Execution w _ x _ (baseFuture n S p x) readVote (basePost x) at result
  simpa only [baseFuture,tag,start,count,Int.toNat_natCast,show ¬(-1:ℤ) = -3 by decide,
    show ¬(1:ℤ) = 0 by decide,ite_false] using result

end LinftySVP.Layered.Main.Impl.Prime
