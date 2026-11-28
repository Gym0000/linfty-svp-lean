import LinftySVP.Layered.Impl.Parameters.PacketHeader

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters.Packet
open Algorithm Structured Model Kit ReduceBasis Prime.Prepare
open private bankAddr from LinftySVP.Layered.Impl.Parameters.PacketSetup

def finishWrites (p slot : ℕ) : Finset ℕ := {slot,218,p,257}

private theorem finish_run {w : Window} {m : Memory} {p slot last count : ℕ}
    (base : m 0 = p) (brk : m 1 = 257) (one : m 208 = 1)
    (slotReg : m 212 = slot) (endReg : m 206 = last) (countReg : m 207 = count)
    (lo : 257 < p) (middle : p < slot) (endAt : slot < last) (space : last ≤ w.hi) (small : count ≤ last) :
    let u := evalBlock finish m
    Steps w (block finish) m u 5 ∧ SameOutside (finishWrites p slot) m u ∧
      u p = (last-p-1 : ℕ) ∧ u slot = count ∧ u 257 = last := by
  have wp := addressWidth (w := w) (x := p) (by omega); have wt := addressWidth (w := w) space
  have wslot := addressWidth (w := w) (x := slot) (by omega)
  have wcount := addressWidth (w := w) (x := count) (by omega)
  have wb : bits (257 : ℤ) ≤ (w.env 0).width := addressWidth (show 257 ≤ w.hi by omega)
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have ws := addressWidth (w := w) (x := last-p) (by omega)
  have wlen := addressWidth (w := w) (x := last-p-1) (by omega)
  have minus : (last : ℤ)-p = (last-p : ℕ) := by omega
  have pred : ((last-p : ℕ) : ℤ)-1 = (last-p-1 : ℕ) := by omega
  have reg : (257 : ℤ).toNat = 257 := rfl
  refine ⟨Steps.block finish ?_,evalBlock_frame (ops := finish) ?_,?_,?_,?_⟩
  all_goals
    simp (config := {failIfUnchanged := false}) (disch := omega) only [
      finish,finishWrites,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
      Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
      List.mem_cons,List.not_mem_nil,or_false,false_or,true_or,or_true,or_imp,forall_and,forall_eq,
      Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Int.toNat_natCast,Finset.mem_insert,
      Finset.mem_singleton,ite_true,ite_false,ite_eq_right,ite_eq_left, *] <;>
    (repeat' apply And.intro) <;> first | trivial | rfl | (intro e h; cases h) | omega

theorem grid_finish (a : Input) {w : Window} {m : Memory} (init : Active a w m) (fit : stdWidth a ≤ w.width)
    (space : gridPtr w (wordsB a.B).length+2*Grid.count a ≤ w.hi) :
    ∃ u k, Steps w (.seq Grid.code (block finish)) m u k ∧ k ≤ Grid.fuel a+5 ∧
      SameOutside (footprint w) m u ∧ PacketData w (0::ctx a) u := by
  let b := wordsB a.B
  let fixed : List ℤ := [0]++b++fields a
  let qs := (scaleGrid a.B a.valid.1).flatMap wordsQ
  let slot := countPtr w b.length
  let p := gridPtr w b.length
  let C := Grid.count a
  let endAt := p+2*C
  have countAt : w.ptr+1+fixed.length = slot := by simp [fixed,fields,slot,countPtr,configPtr]; omega
  have sizeQ : qs.length = 2*C := (pairs_length _).trans (congrArg (2*·)
    (Implementation.ClosureScaleGridMath.scaleGrid_length a.B a.valid.1 a.valid.2))
  have succSlot : slot+1 = p := rfl
  have words : 0::ctx a = (fixed++[(C : ℤ)])++qs := output_eq a
  have len : w.ptr+(0::ctx a).length+1 = endAt := by
    rw [words,List.length_append,List.length_append,sizeQ]
    change w.ptr+(fixed.length+1+2*C)+1 = p+2*C; omega
  have low := w.above
  have sl : w.ptr < slot := by unfold slot countPtr configPtr; omega
  have pl : 257 < p := by omega
  obtain ⟨v,k,grid,bound,gf,cur,data⟩ := Grid.path a fit init.regs pl space
  change SameOutside (Grid.changes p C) m v at gf
  have cap : p+2*C ≤ w.hi := space
  have baseP : w.ptr ≤ p := by omega
  have gb : Grid.bankWrites ⊆ Finset.range 258 := by decide
  have keep (r : ℕ) (n : r ∉ Grid.bankWrites) (h : r < p) :
      v r = m r := gf r (fun mem => by
      rcases Finset.mem_union.mp mem with b|inRange
      · exact n b
      · exact (Nat.not_le_of_lt h) (Finset.mem_Ico.mp inRange).1)
  have base := (keep 0 (by decide) (by omega)).trans init.base
  have brk := (keep 1 (by decide) (by omega)).trans init.brk
  have top := (keep 2 (by decide) (by omega)).trans init.top
  have slotReg := (keep 212 (by decide) (by omega)).trans init.lengthCell
  obtain ⟨out,ofr,head,count,mark⟩ := finish_run (w := w) (p := w.ptr) (slot := slot) (last := endAt) (count := C) base brk cur.one slotReg cur.dest cur.length
    low sl (by change slot < p+2*C; omega) space (by change C ≤ p+2*C; omega)
  let u := evalBlock finish v
  have ownGrid : Grid.changes p C ⊆ footprint w := by
    intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · exact Finset.mem_union_left _ (gb h)
    · have bounds : p ≤ i ∧ i < p+2*C := Finset.mem_Ico.mp h
      exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨baseP.trans bounds.1,bounds.2.trans_le cap⟩)
  have ownEnd : finishWrites w.ptr slot ⊆ footprint w := by
    intro i hi
    simp only [finishWrites,footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico,
      Finset.mem_insert,Finset.mem_singleton] at hi ⊢
    change endAt ≤ w.hi at space
    dsimp [endAt] at space
    omega
  have bank (r : ℕ) (small : r < 257) (ok : r ≠ 218) : u r = v r :=
    ofr r (by simp [finishWrites]; omega)
  have before (t : ℕ) (above : w.ptr < t) (below : t < slot) : u t = m t := by
    apply (ofr t (by simp [finishWrites]; omega)).trans (keep t ?_ (by omega))
    exact fun h => by have := Finset.mem_range.mp (gb h); omega
  have data' : Preprocess.Read u p qs := by
    intro i hi
    exact (ofr _ (by simp [finishWrites]; omega)).trans (data i hi)
  refine ⟨_,_,grid.seq out,by omega,(gf.mono ownGrid).trans (ofr.mono ownEnd),
    (bank 0 (by decide) (by decide)).trans base,(bank 1 (by decide) (by decide)).trans brk,
    (bank 2 (by decide) (by decide)).trans top,?_,len ▸ space,?_,?_⟩
  · change u 257 = _; rw [len]; exact mark
  · change u w.ptr = _; rw [show (0::ctx a).length = endAt-w.ptr-1 by omega]; exact head
  · change Preprocess.Read u (w.ptr+1) (0::ctx a)
    rw [words,Preprocess.read_append,Preprocess.read_append,countAt]
    refine ⟨⟨?_,Preprocess.read_cons.mpr ⟨count,fun i hi => by simp at hi⟩⟩,?_⟩
    · intro i hi
      exact (before _ (by omega) (by omega)).trans (init.fixedWords i hi)
    · have eq : w.ptr+1+(fixed++[(C : ℤ)]).length = p := by simp; omega
      rwa [eq]

end LinftySVP.Layered.Main.Impl.Parameters.Packet
