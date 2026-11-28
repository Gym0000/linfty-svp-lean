import LinftySVP.Layered.Impl.Parameters.EndpointSamples

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters.Endpoints
open Algorithm Structured Model Kit ReduceBasis Preprocess.Radius
set_option backward.isDefEq.respectTransparency true

def loopWrites : Finset ℕ := sampleWrites ∪ Finset.Icc 222 227

structure ScanState (a : Input) (w : Window) (b : Bool) (k left : ℕ) (best : Fraction) (m : Memory) : Prop where
  regs : Constants a.n (linePtr a w b k) m
  leftReg : m 223 = left
  stepReg : m 224 = stride a.n b
  bestReg : best.atRegs m 226

theorem line_high (a : Input) (w : Window) (b : Bool) (i : ℕ) : 257 < linePtr a w b i := by
  have := w.above
  cases b <;> simp [linePtr,startPtr,InverseInput.output,InverseInput.spill] <;> omega

theorem line_end (a : Input) {w : Window} (b : Bool) {i : ℕ} (le : i ≤ a.n) (fits : space a w) :
    linePtr a w b i ≤ w.hi := by
  have mul := Nat.mul_le_mul_right a.n le
  unfold space InverseInput.output InverseInput.spill at fits
  cases b <;> simp [linePtr,startPtr,stride,InverseInput.output,InverseInput.spill]
  · omega
  · rw [show i*(2*a.n) = 2*(i*a.n) by ring]; omega

theorem line_succ (a : Input) (w : Window) (b : Bool) (i : ℕ) :
    linePtr a w b (i+1) = linePtr a w b i+stride a.n b := by
  simp [linePtr,Nat.add_mul,Nat.add_assoc]

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _
local macro "cursor_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) only [
    bestPair,tick,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,false_or,true_or,or_true,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Int.toNat_natCast,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc,ite_true,ite_false,add_zero, *] <;>
  (repeat' apply And.intro) <;> first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem recall_path {w : Window} {m : Memory} (p : Fraction) (rep : p.atRegs m 226)
    {B : ℕ} (width : p.width B) (fit : B ≤ (w.env 0).width) (zero : m 10 = 0) (room : 256 < w.hi) :
    let u := evalBlock bestPair m
    Steps w (block bestPair) m u 2 ∧ SameOutside ({44,45} : Finset ℕ) m u ∧ p.atRegs u 44 := by
  obtain ⟨n,d⟩ := rep
  change m 227 = (p.den : ℤ) at d
  have wn := width.1.trans fit; have wd := width.2.trans fit; have wz : bits 0 = 0 := rfl
  exact ⟨Steps.block bestPair (by cursor_eval),evalBlock_frame (ops := bestPair) (by cursor_eval),
    ⟨by cursor_eval,by cursor_eval⟩⟩

private theorem tick_path {w : Window} {m : Memory} (p : Fraction) (rep : p.atRegs m 44)
    {B : ℕ} (width : p.width B) (fit : B ≤ (w.env 0).width) (z : m 10 = 0) (one : m 9 = 1)
    {base delta n : ℕ} (addr : m 222 = base) (stride : m 224 = delta) (left : m 223 = (n+1 : ℕ))
    (hi : base+delta ≤ w.hi) (count : n+1 ≤ w.hi) (room : 256 < w.hi) :
    let u := evalBlock tick m
    Steps w (block tick) m u 4 ∧ SameOutside ({222,223,226,227} : Finset ℕ) m u ∧ p.atRegs u 226 ∧
      u 222 = (base+delta : ℕ) ∧ u 223 = (n : ℤ) := by
  obtain ⟨pn,pd⟩ := rep
  change m 45 = (p.den : ℤ) at pd
  have wn := width.1.trans fit; have wd := width.2.trans fit; have wz : bits 0 = 0 := rfl
  have w1 : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have wa := addressWidth (w := w) (x := base) (by omega)
  have ws := addressWidth (w := w) (x := delta) (by omega)
  have wc := addressWidth (w := w) count
  have add : (base : ℤ)+delta = (base+delta : ℕ) := (Nat.cast_add ..).symm
  refine ⟨Steps.block tick (by cursor_eval),evalBlock_frame (ops := tick) (by cursor_eval),⟨?_,?_⟩,?_,?_⟩ <;> cursor_eval

theorem loop_path (a : Input) {w : Window} (mode : Bool) (fit : stdWidth a ≤ w.width) (fits : space a w)
    (ls : List (Fin a.n)) (ix : ℕ) (size : ix+ls.length = a.n)
    (indices : ∀ j (hj : j < ls.length), ls[j].val = ix+j) {m : Memory} (src : Source a w m)
    (p : Fraction) (pw : p.width (lineWidth a)) (s : ScanState a w mode ix ls.length p m) :
    let best := (ls.map (sampleValue a mode)).foldl Fraction.take p
    ∃ u k, Steps w (.whilePos 223 (body mode)) m u k ∧ k ≤ 3+ls.length*(36*a.n+27) ∧
      SameOutside loopWrites m u ∧ best.atRegs u 226 ∧ best.width (lineWidth a) := by
  have loc := line_high a w mode ix
  have le := line_end a mode (i := a.n) le_rfl fits
  have dim : a.n ≤ w.hi := by unfold space InverseInput.output InverseInput.spill at fits; omega
  have room : 256 < w.hi := by have := line_high a w mode a.n; omega
  have wf := width_fit a fit
  induction ls generalizing ix m p with
  | nil =>
    have z : m 223 = 0 := s.leftReg
    let u := m.update ctl 1
    have frame : SameOutside loopWrites m u := (SameOutside.refl _ _).update (by decide) _
    exact ⟨_,_,Steps.whileDone (r := (223 : Fin 256)) (by change ¬ 0 < m 223; omega) room
      (z ▸ Nat.zero_le _),by simp,frame,⟨by simpa [u,show ctl=256 from rfl] using s.bestReg.1,
      by simpa [u,show ctl=256 from rfl] using s.bestReg.2⟩,pw⟩
  | cons i ls ih =>
    have iEq : i.val = ix := indices 0 (by simp)
    obtain ⟨t,j,sampled,jb,sf,got,width⟩ := sample_path a mode i src (by simpa only [iEq] using s.regs) fits fit
    have fbank (r : ℕ) (high : 51 < r) (small : r < 256) : t r = m r :=
      sf r (by simp [sampleWrites,show ctl=256 from rfl]; omega)
    have pr : p.atRegs t 226 :=
      ⟨(fbank 226 (by decide) (by decide)).trans s.bestReg.1,(fbank 227 (by decide) (by decide)).trans s.bestReg.2⟩
    have tz : t 10 = 0 := (sf 10 (by decide)).trans s.regs.zero
    obtain ⟨rr,rf,rp⟩ := recall_path (w := w) p pr pw (by omega) tz room
    let v := evalBlock bestPair t
    have fresh : (sampleValue a mode i).atRegs v 46 :=
      ⟨(rf 46 (by decide)).trans got.1,(rf 47 (by decide)).trans got.2⟩
    obtain ⟨z,mx,mf,ans⟩ := max_run p _ rp fresh pw width ((rf 10 (by decide)).trans tz) room wf
    have rfr : SameOutside sampleWrites m z :=
      (sf.trans (rf.mono (by decide))).trans (mf.mono (by decide))
    have keep (r : ℕ) (ok : r ∉ sampleWrites) := rfr r ok
    have z0 := (mf 10 (by decide)).trans ((rf 10 (by decide)).trans tz)
    have next := Fraction.take_width pw width
    have succAddr := line_end a mode (i := ix+1) (by simp at size; omega) fits
    rw [line_succ] at succAddr
    have nine : z 9 = 1 := by exact (keep 9 (by decide)).trans s.regs.one
    obtain ⟨tr,tf,best,ptr,nleft⟩ := tick_path (w := w) _ ans next (by omega) z0 nine
      ((keep 222 (by decide)).trans s.regs.ptr) ((keep 224 (by decide)).trans s.stepReg)
      ((keep 223 (by decide)).trans s.leftReg) succAddr (by simp at size; omega) room
    let y := (evalBlock tick z).update ctl 1
    have post : SameOutside ({222,223,226,227,ctl} : Finset ℕ) z y :=
      (tf.mono (by decide : ({222,223,226,227} : Finset ℕ) ⊆ {222,223,226,227,ctl})).update (by decide) 1
    have rest (r : ℕ) (ok : r ∉ ({222,223,226,227,ctl} : Finset ℕ)) := post r ok
    have transfer (r : ℕ) (h : r < 256) : y r = evalBlock tick z r := by simp [y,show ctl=256 from rfl,h.ne,Finsupp.update_apply]
    have whole := (rfr.mono (Finset.subset_union_left (s₂ := Finset.Icc 222 227))).trans (post.mono (by decide))
    have ys : ScanState a w mode (ix+1) ls.length (p.take (sampleValue a mode i)) y :=
      ⟨⟨(rest 221 (by decide)).trans ((keep 221 (by decide)).trans s.regs.dimension),
        (transfer 222 (by decide)).trans (ptr.trans (congrArg Nat.cast (line_succ ..).symm)),
        (rest 9 (by decide)).trans nine,(rest 10 (by decide)).trans z0,
        (rest 12 (by decide)).trans ((keep 12 (by decide)).trans s.regs.two)⟩,
        (transfer 223 (by decide)).trans nleft,(rest 224 (by decide)).trans ((keep 224 (by decide)).trans s.stepReg),
        (transfer 226 (by decide)).trans best.1,(transfer 227 (by decide)).trans best.2⟩
    have tailIndex (j : ℕ) (hj : j < ls.length) : ls[j].val = (ix+1)+j := by
      have h := indices (j+1) (by simpa using hj)
      change ls[j].val = ix+(j+1) at h
      omega
    obtain ⟨u,k,cont,kb,uf,ok,words⟩ := ih (ix+1) (by simp at size; omega) tailIndex
      (src.keep whole (by decide)) _ next ys (line_high ..)
    have on : 0 < m 223 := by rw [s.leftReg]; simp
    have cw : bits (m 223) ≤ (w.env 0).width := s.leftReg ▸ addressWidth (by simp at size ⊢; omega)
    exact ⟨_,_,Steps.whileMore (r := (223 : Fin 256)) on room cw (sampled.seq (rr.seq (mx.seq tr))) cont,
      by simp only [List.length_cons]; rw [Nat.succ_mul ls.length]; omega,whole.trans uf,ok,words⟩

end LinftySVP.Layered.Main.Impl.Parameters.Endpoints
