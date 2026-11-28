import LinftySVP.Layered.Impl.Parameters.PacketCode
import LinftySVP.Layered.Impl.Parameters.Dimensions
import LinftySVP.Layered.Impl.Parameters.GridLoop

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters.Packet
open Algorithm Structured Model Kit ReduceBasis Prime.Prepare
set_option backward.isDefEq.respectTransparency true

def configPtr (w : Window) (len : ℕ) := w.ptr+len+2
def countPtr (w : Window) (len : ℕ) := configPtr w len+4
def gridPtr (w : Window) (len : ℕ) := countPtr w len+1

def fields (a : Input) : List ℤ := [treeDepth a.n,Q a.n,h a.n,N a.n]

theorem output_eq (a : Input) : 0 :: ctx a =
    [0] ++ wordsB a.B ++ fields a ++ [(Grid.count a : ℤ)] ++
      (scaleGrid a.B a.valid.1).flatMap wordsQ := by
  simp only [ctx,configWords,parameters,fields,List.cons_append,List.append_assoc]
  rw [Implementation.ClosureScaleGridMath.scaleGrid_length a.B a.valid.1 a.valid.2]; rfl

theorem output_room (a : Input) :
    gridPtr (rootWindow a) (wordsB a.B).length+2*Grid.count a ≤ (rootWindow a).hi := by
  obtain ⟨m,h⟩ := (bootstrap_packets_exist a).2
  have cap := (packetData h).room
  rw [output_eq] at cap
  have pairsLen := pairs_length (scaleGrid a.B a.valid.1)
  change ((scaleGrid a.B a.valid.1).flatMap wordsQ).length = _ at pairsLen
  rw [Implementation.ClosureScaleGridMath.scaleGrid_length a.B a.valid.1 a.valid.2] at pairsLen
  change _ = 2*Grid.count a at pairsLen
  simp only [List.length_append,List.length_cons,List.length_nil,fields,pairsLen] at cap
  unfold gridPtr countPtr configPtr; omega

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
local macro "packet_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) only [
    prepare,header,finish,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,false_or,true_or,or_true,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Int.toNat_natCast,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc,ite_true,ite_false,ite_eq_right,ite_eq_left,
    add_zero, *] <;> (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

def prepRegs : Finset ℕ := {208,209,9,214,83,80,81,216}
structure Prepared (p len : ℕ) (q : ℤ) (m : Memory) : Prop where
  one : m 9 = 1
  source : m 80 = (p+1+len : ℕ)
  dest : m 81 = (p+2+len : ℕ)
  count : m 83 = len
  savedQ : m 214 = q
  newHead : m 216 = (p+2+len : ℕ)
  inc : m 208 = 1
  zero : m 209 = 0

private theorem prep_run {w : Window} {m : Memory} {p len : ℕ} {q : ℤ}
    (base : m 0 = p) (head : m p = len) (nodes : m 80 = q) (width : bits q ≤ (w.env 0).width)
    (low : 257 < p) (room : p+2+len ≤ w.hi) :
    let u := evalBlock prepare m
    Steps w (block prepare) m u 9 ∧ SameOutside prepRegs m u ∧ Prepared p len q u := by
  have wp := addressWidth (w := w) (x := p) (by omega)
  have wl := addressWidth (w := w) (x := len) (by omega)
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have wz : bits (0 : ℤ) = 0 := rfl
  have full := addressWidth (w := w) room
  have ad : (p : ℤ)+len = (p+len : ℕ) := (Nat.cast_add ..).symm
  have ap : ((p+len : ℕ) : ℤ)+1 = (p+1+len : ℕ) := by omega
  have dp : ((p+1+len : ℕ) : ℤ)+1 = (p+2+len : ℕ) := by omega
  have wa := addressWidth (w := w) (x := p+len) (by omega)
  have wb := addressWidth (w := w) (x := p+1+len) (by omega)
  exact ⟨Steps.block prepare (by packet_eval),evalBlock_frame (ops := prepare) (by unfold prepRegs; packet_eval),
    ⟨by packet_eval,by packet_eval,by packet_eval,by packet_eval,by packet_eval,by packet_eval,by packet_eval,by packet_eval⟩⟩

def shiftWrites (w : Window) (len : ℕ) := prepRegs ∪ Gamma.Shift.writes (w.ptr+2) len

structure Shifted (a : Input) (w : Window) (m : Memory) : Prop where
  data : readWordsAt m (w.ptr+2) (wordsB a.B)
  ptr : m 216 = configPtr w (wordsB a.B).length
  depth : m 94 = treeDepth a.n
  nodes : m 214 = Q a.n
  precision : m 8 = h a.n
  intensity : m 85 = N a.n
  one : m 208 = 1
  zero : m 209 = 0

theorem scalar_word (a : Input) {w : Window} (fit : stdWidth a ≤ w.width) :
    ∀ z ∈ fields a, bits z ≤ (w.env 0).width := by
  intro z hz
  have inside : z ∈ seeded a := List.mem_append_left _ (List.mem_append_right _
    (List.mem_append_left _ (by simpa only [fields,List.mem_cons,List.mem_nil_iff,List.cons_append,List.nil_append,or_false,parameters] using
      (show z ∈ fields a ++ [((scaleGrid a.B a.valid.1).length : ℤ)] from List.mem_append_left _ hz))))
  have small := seeded_bits a inside
  have le := Nat.le_self_pow (by decide : 6 ≠ 0) (a.n+a.S+payloadBits a+2)
  unfold stdWidth at fit
  change _ ≤ w.width+addressBits (max w.hi 0)+2
  omega

theorem shift_run (a : Input) {w : Window} {m : Memory} (fit : stdWidth a ≤ w.width)
    (base : m 0 = w.ptr) (head : m w.ptr = (wordsB a.B).length)
    (matrix : readWordsAt m (w.ptr+1) (wordsB a.B)) (dim : Dimensions.Result a.n m)
    (space : w.ptr+2+(wordsB a.B).length ≤ w.hi) :
    ∃ u, Steps w (.seq (block prepare) Gamma.Shift.code) m u (9+(8*(wordsB a.B).length+3)) ∧
      SameOutside (shiftWrites w (wordsB a.B).length) m u ∧ Shifted a w u := by
  let len := (wordsB a.B).length
  have low := w.above
  have qw := scalar_word a fit (Q a.n) (by simp [fields])
  obtain ⟨prep,f0,st⟩ := prep_run base head dim.nodes qw low space
  have read := matrix.keep f0 (by omega) (by decide)
  have words (z : ℤ) (hz : z ∈ wordsB a.B) : bits z ≤ (w.env 0).width := by
    have le := Nat.le_self_pow (by decide : 6 ≠ 0) (a.n+a.S+payloadBits a+2)
    have h := seeded_bits a (List.mem_append_left _ (List.mem_append_left _ hz))
    change _ ≤ w.width+addressBits (max w.hi 0)+2
    unfold stdWidth at fit; omega
  have room : Gamma.Shift.Room w (w.ptr+1) (w.ptr+2) len := ⟨by omega,by omega,by omega,space,Or.inl (by omega)⟩
  obtain ⟨u,ran,fr,data⟩ := Gamma.Shift.run room words st.one st.source st.dest st.count read
  have keep (r : ℕ) (small : r < 258) (ok : r ∉ (insert ctl (Finset.Icc 80 83))) :
      u r = evalBlock prepare m r := fr r (by simp [Gamma.Shift.writes] at ok ⊢; omega)
  exact ⟨_,prep.seq ran,f0.union_trans fr,data,(keep 216 (by decide) (by decide)).trans
    (st.newHead.trans (by unfold configPtr; congr 1; omega)),
    (keep 94 (by decide) (by decide)).trans ((f0 94 (by decide)).trans dim.depth),
    (keep 214 (by decide) (by decide)).trans st.savedQ,
    (keep 8 (by decide) (by decide)).trans ((f0 8 (by decide)).trans dim.precision),
    (keep 85 (by decide) (by decide)).trans ((f0 85 (by decide)).trans dim.intensity),
    (keep 208 (by decide) (by decide)).trans st.inc,(keep 209 (by decide) (by decide)).trans st.zero⟩

end LinftySVP.Layered.Main.Impl.Parameters.Packet
