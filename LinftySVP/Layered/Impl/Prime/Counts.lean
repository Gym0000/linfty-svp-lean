import LinftySVP.Layered.Impl.Prime.CallBudget
import LinftySVP.Layered.Impl.Prime.Join
import LinftySVP.Layered.Impl.Prime.Search

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare.Budget
open Algorithm Structured Model Kit
set_option maxHeartbeats 1400000

private def installRetry : Ops := [.add 32 32 6,.const 81 20,.add 32 32 81,.mul 81 10 4]
private def squareTrials : Ops := [.add 12 12 3,.const 81 12,.add 11 6 8,.add 11 11 81,.mul 11 11 12,.mul 11 11 11]
private def installRounds : Ops := [.add 12 12 6,.add 12 12 81]
private def countPieces : List Text := [block installRetry,sizeOf 81 12,block squareTrials,sizeOf 11 12,block installRounds]

private theorem retry_block (w : Window) (m : Memory) (n Y z cap : ℕ) (room : 256 < w.hi)
    (eqn : cap = z+n+20) (input : m 32 = z) (dim : m 6 = n) (lower : m 10 = Y) (two : m 4 = 2)
    (wr : bits (cap:ℤ) ≤ (w.env 0).width) (wn : addressBits n ≤ (w.env 0).width)
    (wY : addressBits Y ≤ (w.env 0).width) (w20 : bits (20:ℤ) ≤ (w.env 0).width)
    (w2 : bits (2:ℤ) ≤ (w.env 0).width) :
    let u := evalBlock installRetry m
    Steps w (block installRetry) m u 4 ∧ SameOutside ({32,81}:Finset ℕ) m u ∧
      u 32 = cap ∧ u 81 = ((2*Y : ℕ) : ℤ) := by
  have log : addressBits z ≤ _ := (cast_bits_le (by omega : z ≤ cap)).trans wr
  have sum : bits ((z:ℤ)+n) ≤ _ := (cast_bits_le (by omega : z+n ≤ cap)).trans wr
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := installRetry) (by simp [installRetry,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_,?_⟩
  · simp [installRetry,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,input,dim,lower,two,wY,wn,log,sum,w20,w2]; omega
  · simp [installRetry,eqn,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,input,dim]
  · simp [installRetry,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,lower,two,mul_comm]

private theorem retry_ops {w n S Y} (m : Memory) (g : Registers n S Y m) (room : 256 < w.hi)
    (W : Fit w n S) (wy : bits (Y:ℤ) ≤ (w.env 0).width) (wr : bits (attempts n S : ℤ) ≤ (w.env 0).width)
    (input : m 32 = Nat.clog 2 (Th.calls n S)) :
    let u := evalBlock installRetry m
    Steps w (block installRetry) m u 4 ∧ SameOutside ({32,81}:Finset ℕ) m u ∧
      u 32 = attempts n S ∧ u 81 = ((2*Y : ℕ) : ℤ) :=
  retry_block w m n Y (Nat.clog 2 (Th.calls n S)) (attempts n S) room (Th.attempts_eq n S) input g.dim
    g.endpoint g.two wr (wordAt W 10) wy (wordAt W 6) (wordAt W 2)

private theorem trials_ops {w n S Y} (m : Memory) (g : Registers n S Y m) (room : 256 < w.hi)
    (W : Fit w n S) (cap : bits (primeTrials n Y : ℤ) ≤ (w.env 0).width)
    (size : m 12 = (2*Y).size) :
    let u := evalBlock squareTrials m
    Steps w (block squareTrials) m u 6 ∧ SameOutside ({11,12,81}:Finset ℕ) m u ∧
      u 11 = (primeTrials n Y : ℕ) ∧ u 81=12 := by
  let b := (2*Y).size
  let a := n+h n+12
  have t : (a*(b+1))^2 = primeTrials n Y := rfl
  have product : a*(b+1) ≤ primeTrials n Y := t ▸ (Nat.le_self_pow (by decide : 2 ≠ 0) (a*(b+1)))
  have aT := (Nat.le_mul_of_pos_right a (Nat.succ_pos _)).trans product
  have bT := (Nat.le_mul_of_pos_left (b+1) (by (dsimp [a]; omega))).trans product
  have word (j : ℕ) (hj : j ≤ primeTrials n Y) : bits (j : ℤ) ≤ (w.env 0).width := (cast_bits_le hj).trans cap
  have w1 : bits (1:ℤ) ≤ _ := wordAt W 1
  have lit : bits (12:ℤ) ≤ (w.env 0).width := (cast_bits_le (by omega : 12 ≤ w.hi)).trans (by simp [Window.env]; omega)
  have wn : addressBits n ≤ _ := wordAt W 10
  have wh : addressBits (h n) ≤ _ := wordAt W 24
  have wB : addressBits b ≤ _ := word b (by omega)
  have wB' : bits ((b:ℤ)+1) ≤ _ := word (b+1) bT
  have raw : bits ((n:ℤ)+h n) ≤ _ := word (n+h n) (by dsimp [a] at aT; omega)
  have first : bits ((n:ℤ)+h n+12) ≤ _ := word a aT
  have fee : bits (((n:ℤ)+h n+12)*((b:ℤ)+1)) ≤ _ := word _ product
  change m 12 = b at size
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := squareTrials) (by
    simp [squareTrials,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_,?_⟩
  · simp [squareTrials,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,size,g.dim,g.precision,g.one,wB,wB',wn,wh,w1,lit,raw,first,fee]; omega
  · rw [← t]; simp [squareTrials,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,size,g.dim,g.precision,g.one,a,sq]
  · simp [squareTrials,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

private theorem rounds_ops {w n S Y} (m : Memory) (g : Registers n S Y m) (room : 256 < w.hi)
    (W : Fit w n S) (T : ℕ) (input : m 12 = T.size) (literal : m 81 = 12)
    (cap : bits (mrRounds n T : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock installRounds m
    Steps w (block installRounds) m u 2 ∧ SameOutside ({12}:Finset ℕ) m u ∧ u 12 = mrRounds n T := by
  have budget : n+12+T.size = mrRounds n T := rfl
  have sw : addressBits T.size ≤ _ := (cast_bits_le (by omega : T.size ≤ mrRounds n T)).trans cap
  have sum : bits ((T.size:ℤ)+n) ≤ _ := (cast_bits_le (by omega : T.size+n ≤ mrRounds n T)).trans cap
  have lit : bits (12:ℤ) ≤ (w.env 0).width := (cast_bits_le (by omega : 12 ≤ w.hi)).trans (by simp [Window.env]; omega)
  have wn : addressBits n ≤ _ := wordAt W 10
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := installRounds) (by simp [installRounds,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
  · simp [installRounds,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,input,literal,g.dim,wn,sw,sum,lit]; omega
  · rw [← budget]; simp [installRounds,evalBlock,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,input,literal,g.dim]; ring

private theorem count_path {w n S Y R T} (l : SearchLimits w n S Y R T) (m : Memory)
    (g : Registers n S Y m) (W : Fit w n S) (Tdef : T = primeTrials n Y) (Rdef : R = mrRounds n T)
    (rW : bits (attempts n S : ℤ) ≤ (w.env 0).width) (orig : m 32 = Nat.clog 2 (Th.calls n S)) :
    ∃ u k, Steps w (sequence countPieces) m u k ∧ k ≤ 5*(2*Y).size+5*T.size+32 ∧
      SameOutside cells m u ∧ Prepared Y T R (attempts n S) u := by
  have room := l.bankRoom
  have w2 : bits (2:ℤ) ≤ (w.env 0).width := wordAt W 2
  let a := evalBlock installRetry m
  obtain ⟨step,fa,cap,dy⟩ := retry_ops m g room W (l.word Y (by omega)) rW orig
  have fa' : SameOutside cells m a := fa.mono (by decide)
  have ga := g.keep fa'
  obtain ⟨b,j,scan,bj,fb,ybits⟩ := size_path (81:Reg) (12:Reg) (by decide) (by decide) (by decide) room w2 a
    ga.zero ga.one ga.two (by change bits (a 81) ≤ _; rw [dy]; exact l.word _ le_rfl)
  change j ≤ 5*(a 81).natAbs.size+10 at bj
  change b 12 = (((a 81).natAbs.size : ℕ) : ℤ) at ybits
  rw [dy,Int.natAbs_natCast] at bj ybits
  have fb' := fa'.trans (fb.mono (by decide))
  let c := evalBlock squareTrials b
  obtain ⟨calcT,fc,ct,c12⟩ := trials_ops b (g.keep fb') room W (Tdef ▸ l.trials) ybits
  have t : c 11 = T := ct.trans (congrArg (fun n : ℕ => (n:ℤ)) Tdef.symm)
  have fc' := fb'.trans (fc.mono (by decide))
  have gc := g.keep fc'
  obtain ⟨d,k,readK,bk,fd,ss⟩ := size_path (11:Reg) (12:Reg) (by decide) (by decide) (by decide) room w2 c
    gc.zero gc.one gc.two (by change bits (c 11) ≤ _; rw [t]; exact l.trials)
  change k ≤ 5*(c 11).natAbs.size+10 at bk
  change d 12 = (((c 11).natAbs.size : ℕ) : ℤ) at ss
  rw [t,Int.natAbs_natCast] at bk ss
  have fd' := fc'.trans (fd.mono (by decide))
  let e := evalBlock installRounds d
  obtain ⟨calcR,fe,r⟩ := rounds_ops d (g.keep fd') room W T ss ((fd 81 (by decide)).trans c12) (Rdef ▸ l.rounds)
  have fr := fd'.trans (fe.mono (by decide))
  have ge := g.keep fr
  exact ⟨e,_,step.seq (scan.seq (calcT.seq (readK.seq (calcR.seq (Steps.skip w e))))),
    by change 4+(j+(6+(k+(2+0)))) ≤ _; omega,fr,ge.one,ge.two,ge.zero,ge.endpoint,
    (fe _ (by decide)).trans ((fd _ (by decide)).trans t),r.trans (congrArg (fun n : ℕ => (n:ℤ)) Rdef.symm),
    (fe _ (by decide)).trans ((fd _ (by decide)).trans ((fc _ (by decide)).trans ((fb _ (by decide)).trans cap)))⟩

theorem budget_path {w n S Y R T} (l : SearchLimits w n S Y R T) (m : Memory)
    (g : Registers n S Y m) (W : Fit w n S) (Tdef : T = primeTrials n Y) (Rdef : R = mrRounds n T)
    (rW : bits (attempts n S : ℤ) ≤ (w.env 0).width) :
    ∃ u k, Steps w budgets m u k ∧
      k ≤ 9*(8*h n).size+5*Nat.clog 2 (Th.calls n S)+5*(2*Y).size+5*T.size+282 ∧
      SameOutside cells m u ∧ Prepared Y T R (attempts n S) u := by
  obtain ⟨v,j,p,bj,f,lg⟩ := call_path m g l.bankRoom W
  obtain ⟨u,k,q,bk,g',out⟩ := count_path l v (g.keep f) W Tdef Rdef rW lg
  change ∃ u k, Steps w (sequence (callPieces++countPieces)) m u k ∧ _
  exact ⟨u,_,join_sequence p q,by omega,f.trans g',out⟩

end LinftySVP.Layered.Main.Impl.Prime.Prepare.Budget
