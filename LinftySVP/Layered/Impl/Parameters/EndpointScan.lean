import LinftySVP.Layered.Impl.Parameters.EndpointLoop
import LinftySVP.Layered.Impl.Parameters.EndpointStart

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters.Endpoints
open Algorithm Structured Model Kit ReduceBasis Preprocess.Radius
set_option backward.isDefEq.respectTransparency true

def beginRegs : Finset ℕ := {9,10,12,222,223,224,226,227}
def dest (b : Bool) : ℕ := if b then 200 else 202
def endRegs (b : Bool) : Finset ℕ := {209,dest b,dest b+1}
def scanWrites (b : Bool) := beginRegs ∪ loopWrites ∪ ({20,21} ∪ Normalize.writes) ∪ endRegs b
def value (a : Input) (b : Bool) : ℚ := if b then scaleLower a.B else scaleUpper a.B a.valid.1
def scanFuel (a : Input) := 100+a.n*(36*a.n+27)+30*lineWidth a

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
local macro "scan_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) only [
    beginScan,beginRegs,endRegs,save,dest,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false,false_or,true_or,
    or_true,or_imp,forall_and,forall_eq,Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,
    Int.toNat_natCast,Finset.mem_insert,Finset.mem_singleton,ite_true,ite_false,Bool.false_eq_true,
    linePtr,startPtr,stride,Nat.zero_mul,Nat.add_zero,add_zero, *] <;>
  (repeat' apply And.intro) <;> first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem begin_path (a : Input) {w : Window} {m : Memory} (b : Bool) (s : Start a w m)
    (fits : space a w) :
    let u := evalBlock (beginScan b) m
    Steps w (block (beginScan b)) m u 8 ∧ SameOutside beginRegs m u ∧
      ScanState a w b 0 a.n Fraction.zero u := by
  obtain ⟨base,dim,inv⟩ := s
  have low := w.above
  have endAt := fits
  change InverseInput.output w a.n+2*(a.n*a.n)+2*a.n+4 ≤ w.hi at endAt
  have room : 256 < w.hi := by unfold InverseInput.output InverseInput.spill at endAt; omega
  have nwin := addressWidth (w := w) (x := a.n) (by omega)
  have iwin := addressWidth (w := w) (x := InverseInput.output w a.n) (by omega)
  have pw := addressWidth (w := w) (x := w.ptr) (by unfold InverseInput.output InverseInput.spill at endAt; omega)
  have wz : bits (0 : ℤ) = 0 := rfl
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := addressWidth (by omega : 1 ≤ w.hi)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := addressWidth (by omega : 2 ≤ w.hi)
  have dd : (a.n : ℤ)+a.n = (2*a.n : ℕ) := by push_cast; ring
  cases b <;> refine ⟨Steps.block _ (by scan_eval),evalBlock_frame (ops := beginScan _) (by scan_eval),
    ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,⟨?_,?_⟩⟩⟩ <;> scan_eval

private def invert : Ops := [.add 20 227 10,.add 21 226 10]

private theorem invert_run {w : Window} {m : Memory} (p : Fraction) (rep : p.atRegs m 226)
    (B : ℕ) (width : p.width B) (fit : B ≤ (w.env 0).width) (room : 256 < w.hi) (zero : m 10 = 0) :
    let u := evalBlock invert m
    Steps w (block invert) m u 2 ∧ SameOutside ({20,21} : Finset ℕ) m u ∧
      u 20 = (p.den : ℤ) ∧ u 21 = p.num := by
  obtain ⟨n,d⟩ := rep
  change m 227 = (p.den : ℤ) at d
  have wn := width.1.trans fit; have wd := width.2.trans fit; have wz : bits 0 = 0 := rfl
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := invert) ?_,?_,?_⟩ <;> unfold invert <;> scan_eval

private theorem save_run {w : Window} {m : Memory} (b : Bool) (q : ℚ) (v : Rational.Pair m 10 q)
    (wn : bits q.num ≤ (w.env 0).width) (wd : bits (q.den : ℤ) ≤ (w.env 0).width) (room : 256 < w.hi) :
    let u := evalBlock (save b) m
    Steps w (block (save b)) m u 3 ∧ SameOutside (endRegs b) m u ∧ Rational.Pair u (dest b) q := by
  have n := v.num; have d : m 11 = (q.den : ℤ) := v.den
  have wz : bits 0 = 0 := rfl
  cases b <;> refine ⟨Steps.block _ (by scan_eval),evalBlock_frame (ops := save _) (by scan_eval),⟨?_,?_⟩⟩ <;> scan_eval

theorem scan_path (a : Input) {w : Window} {m : Memory} (b : Bool) (s : Start a w m) (src : Source a w m)
    (fits : space a w) (fit : stdWidth a ≤ w.width) :
    ∃ u k, Steps w (scan b) m u k ∧ k ≤ scanFuel a ∧ SameOutside (scanWrites b) m u ∧
      Rational.Pair u (dest b) (value a b) := by
  obtain ⟨init,f0,st⟩ := begin_path a b s fits
  let ls := List.finRange a.n
  have len : ls.length = a.n := List.length_finRange
  have one : 1 ≤ lineWidth a := by unfold lineWidth; omega
  have room : 256 < w.hi := by
    have := line_high a w b a.n
    have := line_end a b (i := a.n) le_rfl fits
    omega
  obtain ⟨v,k,run,kb,fr,out,ww⟩ := loop_path a b fit fits ls 0 (by simp [len])
    (by intro j hj; simp [ls]) (src.keep f0 (by decide)) Fraction.zero ⟨Nat.zero_le _,one⟩
    (by rw [len]; exact st)
  rw [len] at kb
  have e : (ls.map (sampleValue a b)).foldl Fraction.take Fraction.zero = selected a b := by
    rw [selected,List.ofFn_eq_map]
  rw [e] at out ww
  have zero := (fr 10 (by decide)).trans st.regs.zero
  have wide := width_fit a fit
  obtain ⟨pre,pf,pn,pd⟩ := invert_run (w := w) _ out _ ww (by omega) room zero
  obtain ⟨t,l,norm,lb,nf,n,d,hn,hd⟩ := Normalize.run _ _ pn pd (lineWidth a) ww.2 ww.1 one room (by omega)
  let q := value a b
  have eq : (((selected a b).den : ℤ) : ℚ)/(selected a b).num = q := by
    rw [Int.cast_natCast,← inv_div]
    change (selected a b).value⁻¹ = _
    cases b
    · rw [selected_columns,inv_inv]; rfl
    · rw [selected_rows]; rfl
  rw [eq] at n d
  obtain ⟨last,lf,done⟩ := save_run (w := w) b q ⟨n,d⟩ (by rw [← n]; exact hn.trans (by omega))
    (by rw [← d]; exact hd.trans (by omega)) room
  exact ⟨_,_,init.seq (run.seq (pre.seq (norm.seq last))),by unfold scanFuel; omega,
    ((f0.union_trans fr).union_trans (pf.union_trans nf)).union_trans lf,done⟩

end LinftySVP.Layered.Main.Impl.Parameters.Endpoints
