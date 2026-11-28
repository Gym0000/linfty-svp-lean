import LinftySVP.Layered.Impl.Prime.Prepare

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare
open Algorithm Structured Model Kit

def powerCells : Finset ℕ := {40,41,42,43,256}
private def mulAcc : Text := .atom (.mul 42 42 40)
private def bitRead : Text := .atom (.emod 43 41 4)
private def square : Ops := [.mul 40 40 40,.ediv 41 41 4]
private def powerBody : Text := sequence [bitRead,.ifPos 43 mulAcc .skip,block square]

private theorem pow_odd (b e acc : ℕ) (he : e%2 = 1) :
    (acc*b)*(b*b)^(e/2) = acc*b^e := by
  conv_rhs => rw [show e = 2*(e/2)+1 by omega,pow_succ,pow_mul,sq]
  ring
private theorem pow_even (b e acc : ℕ) (he : e%2 = 0) : acc*(b*b)^(e/2) = acc*b^e := by
  conv_rhs => rw [show e = 2*(e/2) by omega,pow_mul,sq]

private theorem half_size {v : ℕ} (h : 0 < v) : (v/2).size+1 = v.size := by
  have l := congrArg List.length (Preprocessing.NatEncoding.bits_cons v h)
  simpa only [List.length_cons,Nat.size_eq_bits_len] using l.symm

local macro "pow_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) [bitRead,mulAcc,square,evalBlock,safeBlock,safeOp,
    Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply, *] <;>
  (repeat' apply And.intro) <;> first | assumption | exact True.intro | omega | skip)

private theorem pow_step {w : Window} {b e acc M : ℕ} (m : Memory) (room : 256 < w.hi)
    (one : 1 ≤ b) (ab : 1 ≤ acc) (pos : 0 < e) (cap : acc*b^e ≤ M) (mw : bits (M : ℤ) ≤ (w.env 0).width)
    (ew : bits (e : ℤ) ≤ (w.env 0).width)
    (two : m 4 = 2) (base : m 40 = b) (exp : m 41 = e) (value : m 42 = acc) :
    let next := if e%2 = 0 then acc else acc*b
    ∃ u j, Steps w powerBody m u j ∧ j ≤ 6 ∧ SameOutside powerCells m u ∧
      u 40 = ((b*b : ℕ) : ℤ) ∧ u 41 = ((e/2 : ℕ) : ℤ) ∧ u 42 = (next : ℕ) := by
  have reg : ctl < w.hi := room
  have bb : b ≤ b^e := Nat.le_self_pow pos.ne' _
  have amax : acc ≤ M := (Nat.le_mul_of_pos_right acc (Nat.pow_pos one)).trans cap
  have bmax : b ≤ M := bb.trans ((Nat.le_mul_of_pos_left _ ab).trans cap)
  have prod : acc*b ≤ M := (Nat.mul_le_mul_left acc bb).trans cap
  have bw : addressBits b ≤ _ := (cast_bits_le bmax).trans mw
  have aw : addressBits acc ≤ _ := (cast_bits_le amax).trans mw
  have we : addressBits e ≤ _ := ew
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := by change 1 ≤ _; simp [Window.env]
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := by change 2 ≤ _; simp [Window.env]
  let v := m.update 43 ((e : ℤ)%2)
  have digit : Steps w bitRead m v 1 := by
    simpa [bitRead,v,Named.Op.lower,bank,Op.eval,exp,two] using
      (Steps.atom (w := w) (m := m) (.emod 43 41 4) (by intro d; simp [Named.Op.lower]) (by pow_eval))
  have fv : SameOutside powerCells m v := (SameOutside.refl _ m).update (by decide) _
  have vv : v 42 = acc := by simp [v,Finsupp.update_apply,value]
  have vb : v 40 = b := by simp [v,Finsupp.update_apply,base]
  have arm : ∃ z k, Steps w (.ifPos 43 mulAcc .skip) v z k ∧ k ≤ 3 ∧
      SameOutside powerCells v z ∧ z 42 = ((if e%2 = 0 then acc else acc*b : ℕ) : ℤ) ∧
      z 40 = b ∧ z 41 = e ∧ z 4 = 2 := by
    rcases (show e%2=0 ∨ e%2=1 by omega) with even|odd
    · have eqn : (e : ℤ)%2 = 0 := congrArg (fun i : ℕ => (i : ℤ)) even
      have guard : v 43 = 0 := by simp [v,eqn]
      refine ⟨_,3,Steps.ifFalse (r := (43 : Reg)) (m := v) (by change ¬0 < v 43; omega)
        reg (guard ▸ w0) (Steps.skip w v),le_rfl,(SameOutside.refl _ v).update (by decide) 1,?_⟩
      simp [v,show ctl = 256 from rfl,Finsupp.update_apply,even,value,base,exp,two]
    · have eqn : (e : ℤ)%2 = 1 := congrArg (fun i : ℕ => (i : ℤ)) odd
      have guard : v 43 = 1 := by simp [v,eqn]
      have mul := Steps.atom (w := w) (m := v) (.mul 42 42 40) (by intro d; simp [Named.Op.lower]) (by pow_eval)
      refine ⟨_,2,Steps.ifTrue (r := (43 : Reg)) (m := v) (by change 0 < v 43; omega)
        reg (guard ▸ w1) mul,by decide,(SameOutside.refl powerCells v).update (a := 42) (by decide) _,?_⟩
      simp [v,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,odd,value,base,exp,two]
  obtain ⟨z,k,run,steps,keep,out,bz,ez,tz⟩ := arm
  have finish := Steps.block (w := w) (m := z) square (by pow_eval)
  have fc : SameOutside powerCells z (evalBlock square z) := evalBlock_frame (ops := square) (by
    simp [writesIn,powerCells,square,Named.Op.lower,bank,Op.writeAddress])
  exact ⟨_,_,digit.seq (run.seq (finish.seq (Steps.skip w _))),by change 1+(k+(2+0)) ≤ _; omega,
    (fv.trans keep).trans fc,by pow_eval,by pow_eval,by pow_eval⟩

private theorem pow_loop {w : Window} {M : ℕ} (b e acc : ℕ) (m : Memory) (room : 256 < w.hi)
    (bp : 1 ≤ b) (ap : 1 ≤ acc) (cap : acc*b^e ≤ M) (mw : bits (M : ℤ) ≤ (w.env 0).width)
    (ew : bits (e : ℤ) ≤ (w.env 0).width)
    (two : m 4 = 2) (base : m 40 = b) (exp : m 41 = e) (value : m 42 = acc) :
    ∃ u j, Steps w (.whilePos 41 powerBody) m u j ∧ j ≤ 9*e.size+3 ∧
      SameOutside powerCells m u ∧ u 42 = ((acc*b^e : ℕ) : ℤ) := by
  induction e using Nat.strong_induction_on generalizing b acc m with
  | h e ih =>
    by_cases off : e=0
    · subst e
      have exit := Steps.whileDone (w := w) (r := (41 : Reg)) (m := m) (body := powerBody)
        (by change ¬0 < m 41; omega) room (exp ▸ ew)
      exact ⟨_,3,exit,by simp,(SameOutside.refl _ m).update (a := ctl) (by decide) 1,
        by simpa [show ctl = 256 from rfl,Finsupp.update_apply] using value⟩
    · have pos : 0 < e := by omega
      obtain ⟨u,k,step,bound,frame,ub,ue,ua⟩ := pow_step m room bp ap pos cap mw ew two base exp value
      let next := if e%2=0 then acc else acc*b
      have eqn : next*(b*b)^(e/2) = acc*b^e := by
        dsimp [next]; split <;> first | apply pow_even _ _ _ (by omega) | apply pow_odd _ _ _ (by omega)
      have nx : 1 ≤ next := by unfold next; split <;> first | exact ap | exact Nat.mul_pos ap bp
      let z := u.update ctl 1
      have keep : SameOutside powerCells m z := frame.update (by decide) 1
      have lt : e/2 < e := by omega
      obtain ⟨v,j,rest,restBound,restKeep,result⟩ := ih (e/2) lt (b*b) next z (Nat.mul_pos bp bp) nx
        (eqn ▸ cap) ((cast_bits_le lt.le).trans ew) ((keep 4 (by decide)).trans two)
        (by simpa [z,show ctl = 256 from rfl,Finsupp.update_apply] using ub)
        (by simpa [z,show ctl = 256 from rfl,Finsupp.update_apply] using ue)
        (by simpa [next,z,show ctl = 256 from rfl,Finsupp.update_apply] using ua)
      have trace := Steps.whileMore (r := (41 : Reg)) (m := m) (by change 0 < m 41; omega)
        room (exp ▸ ew) step rest
      exact ⟨v,_,trace,by have := half_size pos; omega,keep.trans restKeep,by rw [eqn] at result; exact result⟩

/-- Ordinary integer exponentiation used for the determinant scale, node
allowance and rejection cap. Every loop iteration squares and halves. -/
theorem power_path {w : Window} (b e : ℕ) (m : Memory) (room : 256 < w.hi) (bp : 1 ≤ b)
    (mw : bits ((b^e : ℕ) : ℤ) ≤ (w.env 0).width) (ew : bits (e : ℤ) ≤ (w.env 0).width)
    (two : m 4 = 2) (base : m 40 = b) (exp : m 41 = e) :
    ∃ u j, Steps w power m u j ∧ j ≤ 9*e.size+4 ∧ SameOutside powerCells m u ∧ u 42 = ((b^e : ℕ) : ℤ) := by
  let v := m.update 42 1
  have first : Steps w (.atom (.const 42 1)) m v 1 := by
    have w1 : bits (1 : ℤ) ≤ (w.env 0).width := by change 1 ≤ _; simp [Window.env]
    exact Steps.atom (w := w) (m := m) (.const 42 1) (by intro d; simp [Named.Op.lower]) (by pow_eval)
  have keep : SameOutside powerCells m v := (SameOutside.refl _ _).update (by decide) _
  obtain ⟨u,k,run,bound,frame,out⟩ := pow_loop (M := b^e) b e 1 v room bp (by decide) (by simp) mw ew
    (by simp [v,Finsupp.update_apply,two]) (by simp [v,Finsupp.update_apply,base])
    (by simp [v,Finsupp.update_apply,exp]) (by simp [v])
  exact ⟨u,_,first.seq (run.seq (Steps.skip w u)),by omega,keep.trans frame,by simpa using out⟩

end LinftySVP.Layered.Main.Impl.Prime.Prepare
