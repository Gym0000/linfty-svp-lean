import LinftySVP.Layered.Impl.Merge.TariffBase

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Tariff
open Algorithm Structured Kit Model
open Machine (Reg)
open private head_run price_run work_run calls_run attempts_run W from LinftySVP.Layered.Impl.Merge.TariffBase

structure Inputs (a : Input) (m : Memory) : Prop where
  dim : m 40 = a.n
  size : m 80 = a.S
  cap : m 42 = (3^a.n : ℕ)
  nodes : m 88 = (Q a.n : ℕ)
  height : m 89 = (2^h a.n : ℕ)
  intensity : m 90 = (N a.n : ℕ)
  zero : m 12 = 0
  one : m 13 = 1
  two : m 14 = 2
  three : m 15 = 3

structure Prices (a : Input) (m : Memory) : Prop where
  fee : m 45 = (overhead a.n a.S : ℕ)
  budget : m 44 = (Wcap a.n a.S : ℕ)
  trials : m 47 = (attempts a.n a.S : ℕ)
  forty : m 92 = 40
  nineteen : m 93 = 19

private theorem size_zero {w : Window} (dst src : Reg) (m : Memory) (v : ℕ)
    (apart : dst.val < 200) (low : 15 < dst.val) (unread : src.val ≠ 215)
    (zero : m 12=0) (one : m 13=1) (two : m 14=2)
    (word : m src.val = v) (clear : m dst.val = 0) (room : 256 < w.hi) (width : v.size ≤ (w.env 0).width) :
    ∃ s j, Steps w (Machine.addBits dst src) m s j ∧ j ≤ 5*v.size+8 ∧
      SameOutside (BitLength.writes dst) m s ∧ s dst.val = (v.size : ℤ) := by
  have fit : bits (↑(0+bits (v:ℤ)) : ℤ) ≤ (w.env 0).width := by
    change (0+v.size).size ≤ _; rw [Nat.zero_add]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans width
  obtain ⟨s,j,r,b,f,out⟩ := BitLength.steps (w := w) dst src m 0 (v:ℤ) apart low unread zero one two word clear room width fit
  change s dst.val = (↑(0+v.size):ℤ) at out
  rw [Nat.zero_add] at out
  exact ⟨s,j,r,b,f,out⟩

private abbrev leftParts := [block head,Machine.literalPower 45 91 128,block priceOps,Machine.literalPower 44 89 8,block workOps]
private abbrev rightParts := [Machine.literalPower 92 92 7,block callOps,Machine.addBits 47 94,block attemptOps]
private def leftWrites : Finset ℕ := {91,92,45,44,213}
private def rightWrites : Finset ℕ := {47,92,93,94,213,215,216,ctl}

private theorem left_amount {w : Window} (a : Input) (m : Memory) {lev xs} (sized : sized w a lev xs) (reg : 256 < w.hi)
    (input : Inputs a m) :
    ∃ u k, Steps w (Machine.chain leftParts) m u k ∧ k ≤ 35 ∧ SameOutside leftWrites m u ∧
      u 45 = (overhead a.n a.S : ℕ) ∧ u 44 = (Wcap a.n a.S : ℕ) ∧ u 92 = (a.S+1 : ℕ) := by
  have width : Scalar.base a ≤ (w.env 0).width := by simpa using Scalar.room a sized (n := 0) (by decide)
  let ws := Implementation.ClosureThreshold.widths a.n a.S
  have P : a.X^128 ≤ overhead a.n a.S := Nat.le_mul_of_pos_left _ (by decide : 0 < 10^60)
  have H : (2^h a.n)^8 ≤ Wcap a.n a.S := by
    rw [budget_eq]
    exact (Nat.le_mul_of_pos_right _ (by positivity : 0 < (3:ℕ)^a.n)).trans
      (Nat.le_mul_of_pos_right _ (Implementation.ClosureThreshold.price_pos ..))
  obtain ⟨start,fa,argument⟩ := head_run a m input.dim input.size input.one reg (Scalar.room a sized (by decide))
  obtain ⟨u,j,fee,jc,fb,raw⟩ := Powers.literal (w := w) 45 91 128 a.X (by decide) (by decide) argument
    ((fa 12 (by decide)).trans input.zero) reg (fun i hi =>
      (Nat.size_le_size ((Nat.pow_le_pow_right a.positive hi).trans P)).trans (ws.price.trans ((W a).trans width)))
  obtain ⟨set,fc,fx⟩ := price_run a u raw reg (Scalar.room a sized (by decide))
  let v := evalBlock priceOps u
  have f : SameOutside leftWrites m v := (fa.mono (by decide)).trans ((fb.mono (by decide)).trans (fc.mono (by decide)))
  obtain ⟨t,i,pow,ic,fd,H8⟩ := Powers.literal (w := w) 44 89 8 (2^h a.n) (by decide) (by decide)
    ((f 89 (by decide)).trans input.height) ((f 12 (by decide)).trans input.zero) reg (fun j hj =>
      (Nat.size_le_size ((Nat.pow_le_pow_right (by positivity) hj).trans H)).trans (ws.workCap.trans ((W a).trans width)))
  have pre := f.trans (fd.mono (show {44,213} ⊆ leftWrites by decide))
  obtain ⟨work,fe,we,s1⟩ := work_run a t H8 ((pre 42 (by decide)).trans input.cap) ((fd 45 (by decide)).trans fx)
    ((pre 80 (by decide)).trans input.size) ((pre 13 (by decide)).trans input.one) reg (Scalar.room a sized (by decide))
  have p := start.seq (fee.seq (set.seq (pow.seq (work.seq (Steps.skip w _)))))
  exact ⟨_,_,p,by omega,pre.trans (fe.mono (by decide)),(fe 45 (by decide)).trans ((fd 45 (by decide)).trans fx),we,s1⟩

private theorem right_amount {w : Window} (a : Input) (m : Memory) {lev xs} (sized : sized w a lev xs) (reg : 256 < w.hi)
    (s1 : m 92 = (a.S+1 : ℕ)) (dim : m 40 = a.n) (q : m 88 = (Q a.n : ℕ)) (n : m 90 = (N a.n : ℕ))
    (budget : m 44 = (Wcap a.n a.S : ℕ)) (zero : m 12 = 0) (one : m 13 = 1) (two : m 14 = 2) (three : m 15 = 3) :
    ∃ u k, Steps w (Machine.chain rightParts) m u k ∧ k ≤ 5*(calls a.n a.S-1).size+39 ∧ SameOutside rightWrites m u ∧
      u 47 = (attempts a.n a.S : ℕ) ∧ u 92 = 40 ∧ u 93 = 19 := by
  have width : Scalar.base a ≤ (w.env 0).width := by simpa using Scalar.room a sized (n := 0) (by decide)
  have val (j : ℕ) (le : j ≤ 7) : ((a.S+1)^j).size ≤ (w.env 0).width := by
    have small := (Nat.pow_le_pow_right (show 0 < a.S+1 by omega) le).trans
      (Nat.le_mul_of_pos_left ((a.S+1)^7) (by decide : 0 < 10000))
    exact (Nat.size_le_size small).trans ((Implementation.ClosureThreshold.widths a.n a.S).scales.trans ((W a).trans width))
  obtain ⟨z,l,power,lc,fp,seventh⟩ := Powers.literal (w := w) 92 92 7 (a.S+1) (by decide) (by decide) s1 zero reg val
  obtain ⟨count,fg,callsReg,clear⟩ := calls_run a z seventh ((fp 40 (by decide)).trans dim)
    ((fp 88 (by decide)).trans q) ((fp 90 (by decide)).trans n) ((fp 44 (by decide)).trans budget)
    ((fp 13 (by decide)).trans one) ((fp 15 (by decide)).trans three) reg (Scalar.room a sized (by decide))
  let v := evalBlock callOps z
  have ready : SameOutside rightWrites m v := (fp.mono (by decide)).trans (fg.mono (by decide))
  have cw : (calls a.n a.S-1).size ≤ (w.env 0).width :=
    (Nat.size_le_size (Nat.sub_le ..)).trans ((Implementation.ClosureThreshold.calls_width a.n a.S).trans ((W a).trans width))
  obtain ⟨u,k,log,kc,fl,out⟩ := size_zero (w := w) 47 94 v (calls a.n a.S-1) (by decide) (by decide) (by decide)
    ((ready 12 (by decide)).trans zero) ((ready 13 (by decide)).trans one) ((ready 14 (by decide)).trans two) callsReg clear reg cw
  have f := ready.trans (fl.mono (show BitLength.writes 47 ⊆ rightWrites by decide))
  obtain ⟨set,fs,tr,forty,nineteen⟩ := attempts_run a u out ((f 40 (by decide)).trans dim) reg (Scalar.room a sized (by decide))
  have path := power.seq (count.seq (log.seq (set.seq (Steps.skip w _))))
  have cost (n k l : ℕ) (b : k ≤ 5*n+8) (g : l ≤ 14) : l+(12+(k+(5+0))) ≤ 5*n+39 := by omega
  exact ⟨_,_,path,cost _ _ _ kc lc,f.trans (fs.mono (by decide)),tr,forty,nineteen⟩

theorem amount {w : Window} (a : Input) (m : Memory) {lev xs} (sz : sized w a lev xs) (reg : 256 < w.hi)
    (input : Inputs a m) :
    ∃ u k, Steps w (Machine.chain first) m u k ∧ k ≤ 5*(calls a.n a.S-1).size+74 ∧
      SameOutside feeWrites m u ∧ Prices a u := by
  obtain ⟨v,i,p,ic,f,fee,budget,s1⟩ := left_amount a m sz reg input
  obtain ⟨u,j,q,jc,g,tr,forty,nineteen⟩ := right_amount a v sz reg s1 ((f 40 (by decide)).trans input.dim)
    ((f 88 (by decide)).trans input.nodes) ((f 90 (by decide)).trans input.intensity) budget
    ((f 12 (by decide)).trans input.zero) ((f 13 (by decide)).trans input.one) ((f 14 (by decide)).trans input.two)
    ((f 15 (by decide)).trans input.three)
  have cost (x i j : ℕ) (hi : i ≤ 35) (hj : j ≤ 5*x+39) : i+j ≤ 5*x+74 := by omega
  exact ⟨_,_,Sequence.append p q,cost _ _ _ ic jc,(f.mono (by decide)).trans (g.mono (by decide)),
    (g 45 (by decide)).trans fee,(g 44 (by decide)).trans budget,tr,forty,nineteen⟩

end LinftySVP.Layered.Main.Impl.Merge.Tariff
