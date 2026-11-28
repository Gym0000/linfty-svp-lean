import LinftySVP.Layered.Impl.Leaf.Sampling

/-! Recover the zero-based proposal rank for the digit pass. A timeout
leaves the same negative tag that the leaf iteration consumes. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Rank

open Algorithm Structured Model Kit Pilot

private def accept : Ops := [.const 34 1,.sub 45 33 34,.const 3 0,.const 5 1]
private def stop : Ops := [.const 3 0,.const 5 (-3)]
private def interpret : Text := .ifPos 33 (block accept) (block stop)
def code : Text := .seq Sampling.code interpret
def interpretWrites : Finset ℕ := {3,5,34,45,256}
def writes : Finset ℕ := Sampling.writes ∪ interpretWrites

def decode (m : Memory) : Answer ℕ := if m 5 < 0 then .error .random else .ok (m 45).toNat

def result (sample : Answer ℕ) (m : Memory) : Prop :=
  m 3 = 0 ∧ match sample with
  | .error _ => m 5 = -3
  | .ok k => m 5 = 1 ∧ m 45 = (k : ℤ)

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "rank_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    accept,stop,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Int.toNat_natCast,Finset.mem_insert,
    Finset.mem_singleton,ite_true,ite_false, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem legal {z : ℤ} {a : ℕ} {e : Stop}
    (out : Draw.decodeUniform a z = .error e) : e = .random := by
  unfold Draw.decodeUniform at out
  split at out <;> simp_all

private theorem decode_result {m : Memory} {a : Answer ℕ} (h : result a m)
    (good : ∀ e, a = .error e → e = .random) : decode m = a := by
  cases a with
  | error e =>
    obtain rfl := good e rfl
    norm_num [decode,h.2]
  | ok a => norm_num [decode,h.2.1,h.2.2]

private theorem interpret_path {w : Window} {m : Memory} {a : ℕ}
    (raw : m 33 = 0 ∨ ∃ rank < a, m 33 = (rank : ℤ)+1)
    (room : ctl < w.hi) (width : bits (a : ℤ) ≤ (w.env 0).width) :
    ∃ u k, Steps w interpret m u k ∧ k ≤ 5 ∧ SameOutside interpretWrites m u ∧
      result (Draw.decodeUniform a (m 33)) u := by
  have bankRoom : 256 < w.hi := room
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  rcases raw with hz|⟨rank,hr,hr'⟩
  · have w3 : bits (-3 : ℤ) ≤ (w.env 0).width := address_word (w := w) (addr := 3) (by omega)
    have safe : safeBlock w stop m := by rank_eval
    have frame : SameOutside interpretWrites m (evalBlock stop m) :=
      evalBlock_frame (by unfold interpretWrites; rank_eval)
    have no : ¬0 < m 33 := by rw [hz]; decide
    refine ⟨_,5,Steps.ifFalse no room (hz ▸ w0) (Steps.block _ safe),le_rfl,frame.update (by decide) 1,?_⟩
    simp [result,Draw.decodeUniform,hz,stop,evalBlock,Named.Op.lower,bankAddr,Op.eval,
      Finsupp.update_apply,show ctl = 256 from rfl]
  · have word : bits ((rank : ℤ)+1) ≤ (w.env 0).width := by
      have eq : (rank : ℤ)+1 = (rank+1 : ℕ) := by omega
      rw [eq]
      exact (cast_bits_le hr).trans width
    have rankEq : ((rank : ℤ)+1)-1 = (rank : ℤ) := by omega
    have value : (m 33).toNat-1 = rank := by rw [hr']; omega
    have on : 0 < m 33 := by rw [hr']; positivity
    have frame : SameOutside interpretWrites m (evalBlock accept m) :=
      evalBlock_frame (by unfold interpretWrites; rank_eval)
    refine ⟨_,5,Steps.ifTrue on room (hr' ▸ word) (Steps.block _ (by rank_eval)),le_rfl,frame,?_⟩
    have decoded : Draw.decodeUniform a (m 33) = .ok rank := by
      unfold Draw.decodeUniform
      rw [value,ite_eq_left ⟨on,hr⟩]
    rw [decoded]
    unfold result
    rank_eval

def execution {a r : ℕ} (pos : 0 < a) (w : Window) (m : Memory) (args : Sampling.Args a r m)
    (room : 257 ≤ w.hi) (width : bits (a : ℤ) ≤ (w.env 0).width)
    (sampleWidth : (Prime.Draw.params a r pos 0).W ≤ (w.env 0).width) :
    Prime.Execution w code m (16+CoordinateDraw.ops a r+5) (uniform a r).value decode
      (fun u => SameOutside writes m u ∧ result (decode u) u) := by
  let begin := Sampling.execution pos w m args room sampleWidth
  let finish (v : Memory) (h : SameOutside Sampling.writes m v ∧
      (v 33 = 0 ∨ ∃ rank < a, v 33 = (rank : ℤ)+1)) :
      Prime.Execution w interpret v 5 (PMF.pure (Draw.decodeUniform a (v 33))) decode
        (fun u => SameOutside writes m u ∧ result (decode u) u) := by
    have room' : ctl < w.hi := by change 256 < w.hi; omega
    let path := interpret_path h.2 room' width
    let u := path.choose
    let k := path.choose_spec.choose
    have trace := path.choose_spec.choose_spec
    have returned := decode_result trace.2.2.2 (fun _ e => legal e)
    have mem : SameOutside writes m u :=
      (h.1.mono Finset.subset_union_left).trans (trace.2.2.1.mono Finset.subset_union_right)
    exact (Prime.Execution.deterministic trace.1 decode
      (fun u => SameOutside writes m u ∧ result (decode u) u) ⟨mem,returned.symm ▸ trace.2.2.2⟩
      _ returned).weaken trace.2.1 (fun _ h => h)
  simpa only [code,PMF.bind_pure] using begin.seq (g := PMF.pure) finish

end LinftySVP.Layered.Main.Impl.Leaf.Rank
