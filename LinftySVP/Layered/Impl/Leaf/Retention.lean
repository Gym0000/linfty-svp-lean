import LinftySVP.Layered.Impl.Leaf.Sampling
import LinftySVP.Layered.Impl.Leaf.Next

/-! Decode the real one-based bounded rejection output.  A successful draw
compares its rank with the canonical Bernoulli numerator. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Retention

open Algorithm Structured Model Kit Pilot

private def compareOps : Ops :=
  [.const 34 1,.sub 35 33 34,.sub 36 128 35,.const 5 1,.const 3 0]
private def keepOps : Ops := [.const 3 1,.const 5 0]
private def timeoutOps : Ops := [.const 3 0,.const 5 (-3)]
private def choose : Text := .ifPos 36 (block keepOps) .skip
private def interpret : Text := .ifPos 33 (.seq (block compareOps) choose) (block timeoutOps)

def code : Text := .seq Sampling.code interpret

def choice (p : ℚ) (x : Answer ℕ) : Answer Bool := x.map (fun k => decide (k < p.num.natAbs))

def decode (m : Memory) : Answer Bool :=
  if m 5 < 0 then .error .random else .ok (decide (0 < m 3))

def branchWord : Answer Bool → ℤ
  | .ok true => 1
  | _ => 0

def statusWord : Answer Bool → ℤ
  | .ok true => 0
  | .ok false => 1
  | .error _ => -3

def result (x : Answer Bool) (m : Memory) : Prop :=
  m 3 = branchWord x ∧ m 5 = statusWord x

def interpretWrites : Finset ℕ := {3,5,34,35,36,256}
def writes : Finset ℕ := Sampling.writes ∪ interpretWrites

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "retain_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    compareOps,keepOps,timeoutOps,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Finset.mem_insert,
    Finset.mem_singleton,ite_true,ite_false, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem stores_decode {m : Memory} {x : Answer Bool} (h : result x m)
    (legal : ∀ e, x = .error e → e = .random) : decode m = x := by
  obtain ⟨flag,status⟩ := h
  cases x with
  | error e =>
    obtain rfl := legal e rfl
    norm_num [decode,flag,status,branchWord,statusWord]
  | ok b => cases b <;> norm_num [decode,flag,status,branchWord,statusWord]

private theorem read_positive {w : Window} {m : Memory} {p : ℚ} {k B : ℕ}
    (draw : m 33 = (k : ℤ)+1) (num : m 128 = p.num.natAbs)
    (dw : bits (m 33) ≤ (w.env 0).width)
    (nw : bits (m 128) ≤ B) :
    let B' := B+1
    bits (k : ℤ) ≤ B →
    ctl < w.hi → B' ≤ (w.env 0).width →
    ∃ u j, Steps w (.seq (block compareOps) choose) m u j ∧ j ≤ 8 ∧
      SameOutside interpretWrites m u ∧ result (.ok (decide (k < p.num.natAbs))) u := by
  dsimp only
  intro kw room fit
  have bankRoom : 256 < w.hi := room
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have rank : ((k : ℤ)+1)-1 = (k : ℤ) := by omega
  have diff : bits ((p.num.natAbs : ℤ)-(k : ℤ)) ≤ (w.env 0).width :=
    (Random.bits_sub_le _ _ (num ▸ nw) kw).trans fit
  let t := evalBlock compareOps m
  have safe : safeBlock w compareOps m := by rw [num] at nw; rw [draw] at dw; retain_eval
  have frame : SameOutside interpretWrites m t :=
    evalBlock_frame (by unfold interpretWrites; retain_eval)
  have flag : t 36 = (p.num.natAbs : ℤ)-(k : ℤ) := by dsimp [t]; retain_eval
  have s0 : t 3 = 0 := by dsimp [t]; retain_eval
  have s1 : t 5 = 1 := by dsimp [t]; retain_eval
  have control : ctl ∈ interpretWrites := by decide
  unfold choose
  by_cases h : k < p.num.natAbs
  · have ok : 0 < t 36 := by rw [flag]; omega
    have keep : safeBlock w keepOps t := by retain_eval
    have keepFrame : SameOutside interpretWrites t (evalBlock keepOps t) :=
      evalBlock_frame (by unfold interpretWrites; retain_eval)
    refine ⟨_,8,(Steps.block _ safe).seq
      (Steps.ifTrue (b := .skip) ok room (flag ▸ diff) (Steps.block _ keep)),le_rfl,frame.trans keepFrame,?_⟩
    unfold result
    simp only [h,decide_true,branchWord,statusWord]
    retain_eval
  · have no : ¬0 < t 36 := by rw [flag]; omega
    refine ⟨_,8,(Steps.block _ safe).seq
      (Steps.ifFalse (a := block keepOps) no room (flag ▸ diff) (Steps.skip w t)),le_rfl,frame.update control 1,?_⟩
    unfold result
    simp [h,branchWord,statusWord,Finsupp.update_apply,show ctl = 256 from rfl,s0,s1]

private theorem read_path {w : Window} {m : Memory} {p : ℚ} {B : ℕ}
    (raw : m 33 = 0 ∨ ∃ k < p.den, m 33 = (k : ℤ)+1)
    (num : m 128 = p.num.natAbs) (nw : bits (m 128) ≤ B)
    (den : bits (p.den : ℤ) ≤ B) (room : ctl < w.hi) (fit : B+1 ≤ (w.env 0).width) :
    let q := choice p (Draw.decodeUniform p.den (m 33))
    ∃ u j, Steps w interpret m u j ∧ j ≤ 9 ∧ SameOutside interpretWrites m u ∧ result q u := by
  dsimp only
  have bankRoom : 256 < w.hi := room
  rcases raw with hz|⟨k,hk,tag⟩
  · have h0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
    have h3 : bits (-3 : ℤ) ≤ (w.env 0).width := by
      exact address_word (w := w) (addr := 3) (by omega)
    have safe : safeBlock w timeoutOps m := by retain_eval
    have frame : SameOutside interpretWrites m (evalBlock timeoutOps m) :=
      evalBlock_frame (by unfold interpretWrites; retain_eval)
    have off : ¬ 0 < m 33 := by rw [hz]; decide
    have control : ctl ∈ interpretWrites := by decide
    refine ⟨_,5,Steps.ifFalse off room (hz ▸ h0) (Steps.block _ safe),by decide,frame.update control 1,?_⟩
    unfold result
    simp [choice,Draw.decodeUniform,hz,Except.map,branchWord,statusWord,
      Finsupp.update_apply,show ctl = 256 from rfl,timeoutOps,evalBlock,Named.Op.lower,bankAddr,Op.eval]
  · have q : Draw.decodeUniform p.den (m 33) = .ok k := by
      have hcast : (k : ℤ)+1 = (k+1 : ℕ) := by omega
      have value : (m 33).toNat-1=k := by
        rw [tag,hcast,Int.toNat_natCast]
        omega
      unfold Draw.decodeUniform
      rw [value,ite_eq_left ⟨(by (rw [tag]; positivity)),hk⟩]
    have hw : bits (m 33) ≤ (w.env 0).width := by
      have hcast : (k : ℤ)+1 = (k+1 : ℕ) := by omega
      exact (tag.trans hcast) ▸ ((cast_bits_le (show k+1 ≤ p.den by omega)).trans (den.trans (by omega)))
    obtain ⟨u,k',path,cost,keep,out⟩ := read_positive (B := B) tag num hw nw
      ((cast_bits_le hk.le).trans den) room fit
    have on : 0 < m 33 := by rw [tag]; positivity
    refine ⟨u,1+k',Steps.ifTrue on room hw path,by omega,keep,?_⟩
    simpa only [q,choice,Except.map] using out

private theorem bernoulli_law (p : ℚ) (r : ℕ) :
    (bernoulli p r).value = ((uniform p.den r).value).bind (fun x => PMF.pure (choice p x)) := by
  rw [Model.bernoulli,andThen,Comp.value_bind]
  congr 1
  funext x
  cases x <;> simp [choice,Except.map,costed]

/-- Same-run retention law, including the timeout atom and physical branch
register for the subsequent list-limit invocation. -/
def execution (w : Window) (m : Memory) (p : ℚ) (r B : ℕ)
    (args : Sampling.Args p.den r m) (num : m 128 = p.num.natAbs) (nw : bits (m 128) ≤ B)
    (den : bits (p.den : ℤ) ≤ B) (fit : B+1 ≤ (w.env 0).width) (room : 257 ≤ w.hi)
    (sampleWidth : (Prime.Draw.params p.den r p.den_pos 0).W ≤ (w.env 0).width) :
    Prime.Execution w code m ((16+CoordinateDraw.ops p.den r)+9) (bernoulli p r).value decode
      (fun u => SameOutside writes m u ∧ result (decode u) u) := by
  let sampled := Sampling.execution p.den_pos w m args room sampleWidth
  let interpretOne (v : Memory) (hv : SameOutside Sampling.writes m v ∧
      (v 33 = 0 ∨ ∃ k < p.den, v 33 = (k : ℤ)+1)) :
      Prime.Execution w interpret v 9 (PMF.pure (choice p (Draw.decodeUniform p.den (v 33)))) decode
        (fun u => SameOutside writes m u ∧ result (decode u) u) := by
    let Y := choice p (Draw.decodeUniform p.den (v 33))
    have num' := (hv.1 128 (by decide)).trans num
    have width' : bits (v 128) ≤ B := (hv.1 128 (by decide)) ▸ nw
    have room' : ctl < w.hi := by change 256 < w.hi; omega
    let foot := read_path hv.2 num' width' den room' fit
    let u := foot.choose
    let j := foot.choose_spec.choose
    have part := foot.choose_spec.choose_spec
    have legal (e : Stop) (he : Y = .error e) : e = .random := by
      dsimp only [Y,choice,Draw.decodeUniform] at he
      split at he <;> simp_all [Except.map]
    have decoded : decode u = Y := stores_decode part.2.2.2 legal
    have seen : SameOutside writes m u :=
      (hv.1.mono Finset.subset_union_left).trans (part.2.2.1.mono Finset.subset_union_right)
    exact (Prime.Execution.deterministic part.1 decode
      (fun u => SameOutside writes m u ∧ result (decode u) u)
      ⟨seen,decoded.symm ▸ part.2.2.2⟩ Y decoded).weaken part.2.1 (fun _ h => h)
  rw [bernoulli_law]
  exact sampled.seq (g := fun x => PMF.pure (choice p x)) interpretOne

end LinftySVP.Layered.Main.Impl.Leaf.Retention
