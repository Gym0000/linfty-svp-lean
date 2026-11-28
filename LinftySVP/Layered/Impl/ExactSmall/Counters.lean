import LinftySVP.Layered.Impl.ExactSmall.ScoringLaw

/-! Two fixed register loops compute the box and the mixed-radix seed.
All working values are bounded before the scan starts. -/

namespace LinftySVP.Layered.Main.Impl.ExactSmall.Counters
open Algorithm Structured Kit
open ReduceBasis (addressWidth)

def powerBody : Ops := [.mul 81 81 82,.sub 80 80 66]
def power : Text := .whilePos 80 (block powerBody)
def powerWrites : Finset ℕ := {ctl,80,81}

theorem power_run {w : Window} {m : Memory} (a b k : ℕ) (ar : m 81 = a) (br : m 82 = b)
    (kr : m 80 = k) (one : m 66 = 1) (room : 256 < w.hi) (positive : 0 < b)
    (aw : (a*b^k).size ≤ (w.env 0).width) (bw : b.size ≤ (w.env 0).width) (kw : k.size ≤ (w.env 0).width) :
    ∃ u, Steps w power m u (5*k+3) ∧ SameOutside powerWrites m u ∧ u 81 = (a*b^k : ℕ) := by
  induction k generalizing a m with
  | zero =>
    refine ⟨_,Steps.whileDone (r := (80 : Fin 256)) (by simp [kr]) room (kr ▸ kw),
      (SameOutside.refl _ _).update (by decide) 1,?_⟩
    simpa [show ctl = 256 from rfl,Finsupp.update_apply] using ar
  | succ k ih =>
    have aub : a ≤ a*b^(k+1) := Nat.le_mul_of_pos_right _ (pow_pos positive _)
    have widthA : addressBits a ≤ (w.env 0).width := (Nat.size_le_size aub).trans aw
    have widthB : addressBits b ≤ (w.env 0).width := bw
    have widthK : bits ((k : ℤ)+1) ≤ (w.env 0).width := by exact_mod_cast kw
    have width1 : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
    have safe : safeBlock w powerBody m := by
      simp [powerBody,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
        operands,memoryAddresses,ar,br,kr,one]
      omega
    have touch : writesIn powerWrites powerBody m := by
      simp [powerBody,writesIn,powerWrites,Named.Op.lower,bank,Op.writeAddress]
    let v := (evalBlock powerBody m).update ctl 1
    have keep : SameOutside powerWrites m v := (evalBlock_frame touch).update (by decide) 1
    have acc : v 81 = (a*b : ℕ) := by
      simp [v,show ctl = 256 from rfl,powerBody,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ar,br]
    have counter : v 80 = (k : ℤ) := by
      simp [v,show ctl = 256 from rfl,powerBody,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,kr,one]
    have product : a*b*b^k = a*b^(k+1) := by ring
    obtain ⟨u,rest,frame,result⟩ := ih (a*b) acc ((keep 82 (by decide)).trans br) counter
      ((keep 66 (by decide)).trans one) (product ▸ aw) ((Nat.size_le_size (Nat.le_succ k)).trans kw)
    have on : 0 < m 80 := by rw [kr]; positivity
    refine ⟨_,?_,keep.trans frame,product ▸ result⟩
    rw [show 5*(k+1)+3 = 1+2+2+(5*k+3) by omega]
    exact Steps.whileMore (r := (80 : Fin 256)) on room (kr ▸ kw) (Steps.block _ safe) rest

def start : Ops := [.add 80 69 74,.add 81 69 66,.add 82 81 81]
def center : Ops := [.add 64 81 74,.add 63 64 64,.add 63 63 66,
  .add 80 69 74,.const 81 1,.add 82 63 74]
def finish : Ops := [.add 75 81 74,.sub 77 75 66,.const 80 2,.ediv 77 77 80,.add 77 77 66]
def code : Text := .seq (block start) (.seq power (.seq (block center) (.seq power (block finish))))
def writes : Finset ℕ := {ctl,63,64,75,77,80,81,82}

private theorem radius_eq (n : ℕ) : (n+1)*(2*(n+1))^n = C14.radius n := by
  simp only [C14.radius,C14.projectionFactor,mul_pow,mul_assoc]

private theorem finish_run {w : Window} {m : Memory} {M : ℕ} (count : m 81 = M)
    (zero : m 74 = 0) (one : m 66 = 1) (positive : 0 < M) (room : 256 < w.hi)
    (mw : M.size ≤ (w.env 0).width) :
    let u := evalBlock finish m
    Steps w (block finish) m u 5 ∧ SameOutside writes m u ∧
      u 75 = (M : ℤ) ∧ u 77 = ((M-1)/2+1 : ℕ) := by
  have mw' : addressBits M ≤ (w.env 0).width := mw
  have msub : (M : ℤ)-1 = (↑(M-1) : ℤ) := by omega
  have before : bits ((M : ℤ)-1) ≤ (w.env 0).width := msub ▸ (Nat.size_le_size (Nat.sub_le M 1)).trans mw
  have half : bits (((M : ℤ)-1)/2) ≤ (w.env 0).width := by
    rw [msub]; exact (Nat.size_le_size ((Nat.div_le_self (M-1) 2).trans (Nat.sub_le M 1))).trans mw
  have w1 : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have w2 : bits 2 ≤ (w.env 0).width := addressWidth (show 2 ≤ w.hi by omega)
  have safe : safeBlock w finish m := by
    simp [finish,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      operands,memoryAddresses,count,zero,one,show bits 0 = 0 from rfl]
    omega
  have touch : writesIn writes finish m := by simp [finish,writesIn,writes,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touch,?_⟩
  simp [evalBlock,finish,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,count,zero,one,msub,Int.natCast_ediv]

/-- Reads n, zero and one. Outputs R, b, M and the exact seed code. -/
theorem run {w : Window} {m : Memory} (n : ℕ) (dim : m 69 = n) (zero : m 74 = 0) (one : m 66 = 1)
    (positive : 0 < n) (room : 256 < w.hi) (word : (C14.count n).size ≤ (w.env 0).width) :
    ∃ u, Steps w code m u (10*n+20) ∧ SameOutside writes m u ∧
      u 64 = (C14.radius n : ℤ) ∧ u 63 = (C14.radix n : ℤ) ∧
      u 75 = (C14.count n : ℤ) ∧ u 77 = ((C14.seed n).val : ℤ) := by
  let R := C14.radius n
  let b := C14.radix n
  have rb : n+1 ≤ R := by
    change n+1 ≤ C14.radius n
    rw [← radius_eq]
    exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have bm : b ≤ C14.count n := Nat.le_self_pow positive.ne' _
  have small {x : ℕ} (h : x ≤ b) : x.size ≤ (w.env 0).width := (Nat.size_le_size (h.trans bm)).trans word
  have bdef : b = 2*R+1 := rfl
  have nw : addressBits n ≤ (w.env 0).width := small (by omega)
  have sw : bits ((n : ℤ)+1) ≤ (w.env 0).width := by
    rw [← Nat.cast_one (R := ℤ),← Nat.cast_add]; exact small (by omega)
  have ow : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have safe : safeBlock w start m := by
    simp [start,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      operands,memoryAddresses,dim,zero,one,show bits 0 = 0 from rfl]; omega
  have touch : writesIn writes start m := by simp [start,writesIn,writes,Named.Op.lower,bank,Op.writeAddress]
  let v := evalBlock start m
  have a : v 81 = (n+1 : ℕ) ∧ v 82 = (2*(n+1) : ℕ) ∧ v 80 = (n : ℤ) := by
    simp [v,start,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,dim,zero,one]; ring
  have keep : SameOutside writes m v := evalBlock_frame touch
  obtain ⟨t,first,fw,rval⟩ := power_run _ _ _ a.1 a.2.1 a.2.2 ((keep 66 (by decide)).trans one)
    room (by omega) (by rw [radius_eq]; exact small (by omega)) (small (by omega)) nw
  rw [radius_eq] at rval
  have f : SameOutside writes m t := keep.trans (fw.mono (by decide))
  have z := (f 74 (by decide)).trans zero
  have o := (f 66 (by decide)).trans one
  have d := (f 69 (by decide)).trans dim
  have rwid : addressBits (C14.radius n) ≤ (w.env 0).width := small (show R ≤ b by omega)
  have twice : bits ((R : ℤ)+R) ≤ (w.env 0).width := by
    rw [← Nat.cast_add]; exact small (by omega)
  have rbase : (R : ℤ)+R+1 = (b : ℤ) := by rw [bdef]; push_cast; ring
  have bwidth : addressBits b ≤ (w.env 0).width := small le_rfl
  have sc : safeBlock w center t := by
    change t 81 = (R : ℤ) at rval
    change addressBits R ≤ _ at rwid
    simp [center,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,Finsupp.update_apply,
      operands,memoryAddresses,rval,z,o,d,rbase,show bits 0 = 0 from rfl]; omega
  let y := evalBlock center t
  have wc : writesIn writes center t := by simp [center,writesIn,writes,Named.Op.lower,bank,Op.writeAddress]
  have g : SameOutside writes m y := f.trans (evalBlock_frame wc)
  have vals : y 64 = (R : ℤ) ∧ y 63 = (b : ℤ) ∧ y 81 = (1 : ℕ) ∧ y 82 = (b : ℤ) ∧ y 80 = (n : ℤ) := by
    change t 81 = (R : ℤ) at rval
    simp [y,center,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rval,z,o,d,rbase]
  obtain ⟨v',second,swrt,mval⟩ := power_run 1 b n vals.2.2.1 vals.2.2.2.1 vals.2.2.2.2
    ((g 66 (by decide)).trans one) room (by omega) (by simpa only [one_mul,b,C14.count] using word) bwidth nw
  have all := g.trans (swrt.mono (show powerWrites ⊆ writes by decide))
  have mval' : v' 81 = (C14.count n : ℤ) := by simpa only [one_mul,b,C14.count] using mval
  obtain ⟨final,_,Mreg,seedreg⟩ := finish_run mval' ((all 74 (by decide)).trans zero)
    ((all 66 (by decide)).trans one) (pow_pos (show 0 < b by omega) n) room word
  have finishWrites : writesIn {75,77,80} finish v' := by simp [finish,writesIn,Named.Op.lower,bank,Op.writeAddress]
  have last := evalBlock_frame finishWrites
  refine ⟨_,?_,all.trans (last.mono (by decide)),
    (last 64 (by decide)).trans ((swrt 64 (by decide)).trans vals.1),
    (last 63 (by decide)).trans ((swrt 63 (by decide)).trans vals.2.1),Mreg,?_⟩
  · have steps := (Steps.block _ safe).seq (first.seq ((Steps.block _ sc).seq (second.seq final)))
    rw [show 10*n+20 = 3+(5*n+3+(6+(5*n+3+5))) by omega]
    exact steps
  · rwa [seed_val positive]

end LinftySVP.Layered.Main.Impl.ExactSmall.Counters
