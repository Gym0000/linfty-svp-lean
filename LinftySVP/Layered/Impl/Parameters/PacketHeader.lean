import LinftySVP.Layered.Impl.Parameters.PacketSetup
import LinftySVP.Layered.Impl.Prime.Join
import LinftySVP.Layered.Impl.Preprocess.Memory

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters.Packet
open Algorithm Structured Model Kit ReduceBasis Prime.Prepare
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency true
open private bankAddr from LinftySVP.Layered.Impl.Parameters.PacketSetup

def headerWrites (p f : ℕ) :=
  ({204,205,206,207,212,p+1,f,f+1,f+2,f+3} : Finset ℕ)

structure HeadResult (p f n : ℕ) (a b c d : ℤ) (m : Memory) : Prop where
  tag : m (p+1) = 0
  depth : m f = a
  nodes : m (f+1) = b
  precision : m (f+2) = c
  intensity : m (f+3) = d
  lengthCell : m 212 = (f+4 : ℕ)
  cursor : m 206 = (f+5 : ℕ)
  count : m 207 = 0
  ratioN : m 204 = (n^3+1 : ℕ)
  ratioD : m 205 = (n^3 : ℕ)

private theorem header_run {w : Window} {m : Memory} {p f n : ℕ} {a b c d : ℤ}
    (base : m 0 = p) (atF : m 216 = f) (dim : m 221 = n) (one : m 208 = 1) (zero : m 209 = 0)
    (dep : m 94 = a) (nodes : m 214 = b) (prec : m 8 = c) (intens : m 85 = d)
    (low : 257 < p) (pos : p+1 < f) (room : f+5 ≤ w.hi) (nw : bits (n : ℤ) ≤ (w.env 0).width)
    (sqw : bits ((n*n : ℕ) : ℤ) ≤ (w.env 0).width) (cube : bits ((n^3 : ℕ) : ℤ) ≤ (w.env 0).width)
    (aw : bits a ≤ (w.env 0).width) (bw : bits b ≤ (w.env 0).width)
    (cw : bits c ≤ (w.env 0).width) (dw : bits d ≤ (w.env 0).width) :
    let u := evalBlock header m
    Steps w (block header) m u 16 ∧ SameOutside (headerWrites p f) m u ∧ HeadResult p f n a b c d u := by
  have wp := addressWidth (w := w) (x := p) (by omega)
  have wp1 := addressWidth (w := w) (x := p+1) (by omega)
  have wf := addressWidth (w := w) (x := f) (by omega)
  have wf1 := addressWidth (w := w) (x := f+1) (by omega)
  have wf2 := addressWidth (w := w) (x := f+2) (by omega)
  have wf3 := addressWidth (w := w) (x := f+3) (by omega)
  have wf4 := addressWidth (w := w) (x := f+4) (by omega)
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have wz : bits (0 : ℤ) = 0 := rfl
  have p1 : (p : ℤ)+1 = (p+1 : ℕ) := by omega
  have f1 : (f : ℤ)+1 = (f+1 : ℕ) := by omega
  have f2 : ((f+1 : ℕ) : ℤ)+1 = (f+2 : ℕ) := by omega
  have f3 : ((f+2 : ℕ) : ℤ)+1 = (f+3 : ℕ) := by omega
  have f4 : ((f+3 : ℕ) : ℤ)+1 = (f+4 : ℕ) := by omega
  have f5 : ((f+4 : ℕ) : ℤ)+1 = (f+5 : ℕ) := by omega
  have sq : (n : ℤ)*n = (n*n : ℕ) := (Nat.cast_mul ..).symm
  have cu : ((n*n : ℕ) : ℤ)*n = (n^3 : ℕ) := by push_cast; ring
  have cu1 : ((n^3 : ℕ) : ℤ)+1 = (n^3+1 : ℕ) := by omega
  let u := evalBlock header m
  have calcBlock : safeBlock w header m ∧ writesIn (headerWrites p f) header m ∧ HeadResult p f n a b c d u := by
    refine ⟨?_,?_,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals
      simp (config := {failIfUnchanged := false}) (disch := omega) only [
        u,header,headerWrites,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
        Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
        List.mem_cons,List.not_mem_nil,or_false,false_or,true_or,or_true,or_imp,forall_and,forall_eq,
        Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Int.toNat_natCast,Finset.mem_insert,
        Finset.mem_singleton,ite_true,ite_false,ite_eq_right,ite_eq_left,add_zero, *] <;>
      (repeat' apply And.intro) <;> first | trivial | rfl | (intro e h; cases h) | omega
  exact ⟨Steps.block header calcBlock.1,evalBlock_frame calcBlock.2.1,calcBlock.2.2⟩

structure Before (a : Input) (w : Window) (m : Memory) : Prop where
  basis : readWordsAt m (w.ptr+1) (wordsB a.B)
  len : m w.ptr = (wordsB a.B).length
  base : m 0 = w.ptr
  brk : m 1 = 257
  top : m 2 = w.hi
  dim : m 221 = a.n
  computed : Dimensions.Result a.n m
  lower : Rational.Pair m 200 (scaleLower a.B)
  upper : Rational.Pair m 202 (scaleUpper a.B a.valid.1 : ℚ)

structure Active (a : Input) (w : Window) (m : Memory) : Prop where
  regs : Grid.Cursor a 0 (gridPtr w (wordsB a.B).length) m
  lengthCell : m 212 = countPtr w (wordsB a.B).length
  base : m 0 = w.ptr
  brk : m 1 = 257
  top : m 2 = w.hi
  fixedWords : readWordsAt m (w.ptr+1) ([0] ++ wordsB a.B ++ fields a)

private theorem fields_read {m : Memory} {p f n} {a : Input}
    (h : HeadResult p f n (treeDepth a.n) (Q a.n) (Algorithm.h a.n) (N a.n) m) : readWordsAt m f (fields a) := by
  intro i hi
  have l : (fields a).length = 4 := rfl
  rw [l] at hi
  interval_cases i <;> first | exact h.depth | exact h.nodes | exact h.precision | exact h.intensity

theorem begin_run (a : Input) {w : Window} {m : Memory} (before : Before a w m) (fit : stdWidth a ≤ w.width)
    (space : gridPtr w (wordsB a.B).length ≤ w.hi) :
    ∃ u, Steps w beginOutput m u (9+(8*(wordsB a.B).length+3)+16) ∧
      SameOutside (footprint w) m u ∧ Active a w u := by
  let len := (wordsB a.B).length
  let f := configPtr w len
  have low := w.above
  have high : f+5 ≤ w.hi := space
  have mid : f = w.ptr+2+len := by unfold f configPtr; omega
  obtain ⟨s,sh,sf,v⟩ := shift_run a fit before.base before.len before.basis before.computed (by omega)
  have keep (r : ℕ) (small : r < 258) (notPrep : r ∉ prepRegs)
      (notShift : r ∉ insert ctl (Finset.Icc 80 83)) : s r = m r := by
    apply sf
    simp only [shiftWrites,Gamma.Shift.writes,Finset.mem_insert,Finset.mem_union,Finset.mem_Ico,not_or] at notShift ⊢
    exact ⟨notPrep,notShift.1,notShift.2,by omega⟩
  have powers := Grid.factorsWidth a
  have fits := Grid.width_fits a fit
  have n3 := powers.2.1.trans (by omega : Grid.ceilingWidth a ≤ (w.env 0).width)
  have nSq : a.n*a.n ≤ a.n^3 := by
    rw [← sq]; exact Nat.pow_le_pow_right a.valid.1 (by decide)
  have wn := (cast_bits_le ((Nat.le_mul_self a.n).trans nSq)).trans n3
  have ws := (cast_bits_le nSq).trans n3
  have bill := scalar_word a fit
  obtain ⟨head,hf,done⟩ := header_run (w := w) ((keep 0 (by decide) (by decide) (by decide)).trans before.base) v.ptr
    ((keep 221 (by decide) (by decide) (by decide)).trans before.dim) v.one v.zero v.depth v.nodes v.precision v.intensity
    low (by omega : w.ptr+1 < f) high wn ws n3 (bill _ (by simp [fields])) (bill _ (by simp [fields]))
    (bill _ (by simp [fields])) (bill _ (by simp [fields]))
  let u := evalBlock header s
  change SameOutside (headerWrites w.ptr f) s u at hf
  have hfreg (r : ℕ) (small : r < 258) (no : r≠204 ∧ r≠205 ∧ r≠206 ∧ r≠207 ∧ r≠212) :
      u r = s r := hf r (by simp [headerWrites]; omega)
  have stable (r : ℕ) (small : r < 258) (a1 : r ∉ prepRegs) (a2 : r ∉ insert ctl (Finset.Icc 80 83))
      (a3 : r≠204 ∧ r≠205 ∧ r≠206 ∧ r≠207 ∧ r≠212) : u r = m r :=
    (hfreg r small a3).trans (keep r small a1 a2)
  have lo : Rational.Pair u 200 (scaleAt a.B 0) := by
    rw [scaleAt,pow_zero,mul_one]
    exact ⟨(stable 200 (by decide) (by decide) (by decide) (by decide)).trans before.lower.num,
      (stable 201 (by decide) (by decide) (by decide) (by decide)).trans before.lower.den⟩
  have up : Rational.Pair u 202 (scaleUpper a.B a.valid.1 : ℚ) :=
    ⟨(stable 202 (by decide) (by decide) (by decide) (by decide)).trans before.upper.num,
      (stable 203 (by decide) (by decide) (by decide) (by decide)).trans before.upper.den⟩
  have owns : shiftWrites w len ∪ headerWrites w.ptr f ⊆ footprint w := by
    intro i hi
    simp only [shiftWrites,Gamma.Shift.writes,prepRegs,headerWrites,footprint,Finset.mem_union,Finset.mem_range,
      Finset.mem_Icc,Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton,show ctl=256 from rfl] at hi ⊢
    omega
  refine ⟨_,associate (sh.seq head),(sf.union_trans hf).mono owns,
    ⟨lo,up,done.ratioN,done.ratioD,done.cursor,done.count,(hfreg 208 (by decide) (by decide)).trans v.one,
      (hfreg 209 (by decide) (by decide)).trans v.zero⟩,done.lengthCell,
    (stable 0 (by decide) (by decide) (by decide) (by decide)).trans before.base,
    (stable 1 (by decide) (by decide) (by decide) (by decide)).trans before.brk,
    (stable 2 (by decide) (by decide) (by decide) (by decide)).trans before.top,?_⟩
  apply Preprocess.read_append.mpr
  constructor
  · apply Preprocess.read_cons.mpr
    refine ⟨done.tag,?_⟩
    intro i hi
    have earlier : w.ptr+2+i < f := by change i < len at hi; omega
    exact (hf _ (by simp [headerWrites]; omega)).trans (v.data i hi)
  · have eq : w.ptr+1+([0]++wordsB a.B).length = f := by simp [f,configPtr,len]; omega
    rw [eq]; exact fields_read done

end LinftySVP.Layered.Main.Impl.Parameters.Packet
