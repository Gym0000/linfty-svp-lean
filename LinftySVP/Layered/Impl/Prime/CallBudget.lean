import LinftySVP.Layered.Impl.Prime.BudgetMath

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare.Budget
open Algorithm Structured Model Kit

private def scaleOps : Ops := [.const 82 10000,.mul 81 81 82,.add 82 80 3,.mul 81 81 82,
  .add 82 6 7,.add 82 82 3]
private def priceOps : Ops := [.const 84 (10^60),.mul 82 82 84,.mul 82 82 83,.const 84 8,.mul 84 84 8]
private def totalOps : Ops := [.mul 82 82 84,.const 84 3,.mul 84 84 85,.add 86 6 3,.mul 84 84 86,
  .add 82 82 84,.add 82 82 86,.mul 81 81 82]

def callPieces : List Text := [.atom (.add 81 7 3),powerCall (.reg 81) (.lit 7) 81,block scaleOps,
  powerCall (.reg 82) (.lit 128) 82,block priceOps,powerCall (.lit 2) (.reg 84) 84,block totalOps,clogOf 81 32]

abbrev Fit (w : Window) (n S : ℕ) := ∀ z ∈ values n S, bits (z:ℤ) ≤ (w.env 0).width

set_option maxHeartbeats 1000000

/-- Project the stated width of an individual value in the fixed operand list. -/
theorem wordAt {w n S} (W : Fit w n S) (i : Fin 35) :
    bits (((values n S)[i.val]'i.isLt : ℕ) : ℤ) ≤ (w.env 0).width :=
  W _ (List.getElem_mem i.isLt)

private theorem scale_ops {w n S Y} (m : Memory) (g : Registers n S Y m) (room : 256 < w.hi)
    (W : Fit w n S) (base : m 81 = scale S) :
    let u := evalBlock scaleOps m
    Steps w (block scaleOps) m u 6 ∧ SameOutside ({81,82}:Finset ℕ) m u ∧
      u 81 = (multiplier n S : ℕ) ∧ u 82 = ((n+S+1 : ℕ) : ℤ) := by
  have w100 : bits (10000:ℤ) ≤ _ := wordAt W 8
  have w1 : bits (1:ℤ) ≤ _ := wordAt W 1
  have wn : addressBits n ≤ _ := wordAt W 10
  have ws : addressBits S ≤ _ := wordAt W 11
  have wq : addressBits (Q n) ≤ _ := wordAt W 17
  have wqs : bits ((Q n : ℤ)+1) ≤ _ := wordAt W 18
  have wsum : bits ((n:ℤ)+S) ≤ _ := wordAt W 12
  have wa : addressBits (scale S) ≤ _ := wordAt W 15
  have wb : bits ((scale S : ℤ)*10000) ≤ _ := wordAt W 16
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := scaleOps) (by simp [scaleOps,writesIn,Named.Op.lower,bank,
    Op.writeAddress]),?_,?_⟩
  · simp [scaleOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,base,g.one,g.nodes,g.dim,g.size,w100,w1,wn,ws,wq,wqs,wsum,wa,wb]; omega
  all_goals simp [scaleOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,base,g.one,g.nodes,
    g.dim,g.size,multiplier,scales]

private def priceBlock (fee : ℤ) : Ops :=
  [.const 84 fee,.mul 82 82 84,.mul 82 82 83,.const 84 8,.mul 84 84 8]

private theorem priceBlock_spec (w : Window) (room : 256 < w.hi) (m : Memory) (fee a t h : ℤ)
    (inA : m 82 = a) (inT : m 83 = t) (inH : m 8 = h)
    (wc : bits fee ≤ (w.env 0).width) (wx : bits a ≤ (w.env 0).width) (wp : bits (a*fee) ≤ (w.env 0).width)
    (wt : bits t ≤ (w.env 0).width) (wh : bits h ≤ (w.env 0).width) (w8 : bits (8:ℤ) ≤ (w.env 0).width) :
    let u := evalBlock (priceBlock fee) m
    Steps w (block (priceBlock fee)) m u 5 ∧ SameOutside ({82,84}:Finset ℕ) m u ∧ u 82 = a*fee*t ∧ u 84 = 8*h := by
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := priceBlock fee) (by simp [priceBlock,writesIn,Named.Op.lower,bank,
    Op.writeAddress]),?_,?_⟩
  · simp [priceBlock,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,inA,inT,inH,wc,wx,wp,wt,wh,w8]; omega
  all_goals simp [priceBlock,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,inA,inT,inH]

private theorem price_ops {w n S Y} (m : Memory) (g : Registers n S Y m) (room : 256 < w.hi)
    (W : Fit w n S) (base : m 82 = xPower n S) :
    let u := evalBlock priceOps m
    Steps w (block priceOps) m u 5 ∧ SameOutside ({82,84}:Finset ℕ) m u ∧
      u 82 = (weighted n S : ℕ) ∧ u 84 = ((8*h n : ℕ) : ℤ) := by
  have wc : bits ((10:ℤ)^60) ≤ _ := wordAt W 9
  have wx : addressBits (xPower n S) ≤ _ := wordAt W 20
  have wp : bits ((xPower n S : ℤ)*(10:ℤ)^60) ≤ _ := wordAt W 21
  have wt : bits ((3:ℤ)^n) ≤ _ := wordAt W 22
  have wh : addressBits (h n) ≤ _ := wordAt W 24
  have w8 : bits (8:ℤ) ≤ _ := wordAt W 5
  obtain ⟨run,frame,work,power⟩ := priceBlock_spec w room m ((10:ℤ)^60) _ _ _ base g.threePow g.precision wc wx wp wt wh w8
  exact ⟨run,frame,by simpa only [priceOps,priceBlock,weighted,priced,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using work,
    by simpa only [priceOps,priceBlock,Nat.cast_mul,Nat.cast_ofNat] using power⟩

private theorem total_ops {w n S Y} (m : Memory) (g : Registers n S Y m) (room : 256 < w.hi)
    (W : Fit w n S) (left : m 81 = multiplier n S) (right : m 82 = weighted n S)
    (twoPow : m 84 = (2^(8*h n) : ℕ)) :
    let u := evalBlock totalOps m
    Steps w (block totalOps) m u 8 ∧ SameOutside ({81,82,84,86}:Finset ℕ) m u ∧ u 81 = (Th.calls n S : ℕ) := by
  have wL : addressBits (multiplier n S) ≤ _ := wordAt W 19
  have wR : addressBits (weighted n S) ≤ _ := wordAt W 23
  have wPw : bits ((2:ℤ)^(8*h n)) ≤ _ := wordAt W 26
  have wW : bits ((weighted n S : ℤ)*(2:ℤ)^(8*h n)) ≤ _ := wordAt W 27
  have w3 : bits (3:ℤ) ≤ _ := wordAt W 3
  have w1 : bits (1:ℤ) ≤ _ := wordAt W 1
  have wN : addressBits (N n) ≤ _ := wordAt W 28
  have w3N : bits (3*(N n : ℤ)) ≤ _ := wordAt W 29
  have wn : addressBits n ≤ _ := wordAt W 10
  have wnext : bits ((n:ℤ)+1) ≤ _ := wordAt W 30
  have we : bits (3*(N n : ℤ)*((n:ℤ)+1)) ≤ _ := wordAt W 31
  have wf : bits ((weighted n S : ℤ)*(2:ℤ)^(8*h n)+3*(N n : ℤ)*((n:ℤ)+1)) ≤ _ :=
    wordAt W 32
  have wt : bits ((weighted n S : ℤ)*(2:ℤ)^(8*h n)+3*(N n : ℤ)*((n:ℤ)+1)+((n:ℤ)+1)) ≤ _ :=
    wordAt W 33
  refine ⟨Steps.block _ ?_,evalBlock_frame (ops := totalOps) (by
    simp [totalOps,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
  · simp [totalOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,left,right,twoPow,g.intensity,g.dim,g.one,wL,wR,wPw,wW,w3,w1,wN,w3N,wn,wnext,we,wf,wt]; omega
  · rw [← calls_eq]
    simp [totalOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,left,right,twoPow,g.intensity,g.dim,
      g.one,tail,work,extra]

/-- Through the physical logarithm of the rejection allocation. -/
theorem call_path {w n S Y} (m : Memory) (g : Registers n S Y m) (room : 256 < w.hi) (W : Fit w n S) :
    ∃ u j, Steps w (sequence callPieces) m u j ∧
      j ≤ 9*(8*h n).size+5*Nat.clog 2 (Th.calls n S)+250 ∧ SameOutside cells m u ∧ u 32 = Nat.clog 2 (Th.calls n S) := by
  have w1 : bits (1:ℤ) ≤ _ := wordAt W 1
  have wS : addressBits S ≤ _ := wordAt W 11
  let a := m.update 81 ((S+1 : ℕ) : ℤ)
  have head : Steps w (.atom (.add 81 7 3)) m a 1 := by
    simpa [a,Named.Op.lower,bank,Op.eval,g.one,g.size] using
      (Steps.atom (w := w) (m := m) (.add 81 7 3) (by intro tag; simp [Named.Op.lower]) (by
        simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,g.one,g.size,w1,wS]; omega))
  have fa : SameOutside cells m a := (SameOutside.refl _ _).update (a := 81) (by decide) _
  have ga := g.keep fa
  obtain ⟨b,i,p₁,b₁,kb,bs⟩ := powerCall_path (.reg 81) (.lit 7) 81 (S+1) 7 a room trivial (by omega)
    ga.zero ga.two (by change a 81 = _; simp [a]) rfl (wordAt W 14) (wordAt W 4) (wordAt W 15)
  have fb := fa.trans (kb.mono (by decide))
  let c := evalBlock scaleOps b
  obtain ⟨p₂,kc,cm,ce⟩ := scale_ops b (g.keep fb) room W bs
  have fc := fb.trans (kc.mono (by decide))
  have gc := g.keep fc
  obtain ⟨d,j,p₃,b₃,kd,dx⟩ := powerCall_path (.reg 82) (.lit 128) 82 (n+S+1) 128 c room trivial (by omega)
    gc.zero gc.two ce rfl (wordAt W 13) (wordAt W 7) (wordAt W 20)
  have fd := fc.trans (kd.mono (by decide))
  let e := evalBlock priceOps d
  obtain ⟨p₄,ke,ec,ex⟩ := price_ops d (g.keep fd) room W dx
  have fe := fd.trans (ke.mono (by decide))
  have ge := g.keep fe
  obtain ⟨f,k,p₅,b₅,kf,fp⟩ := powerCall_path (.lit 2) (.reg 84) 84 2 (8*h n) e room
    (by change (84:Reg) ≠ 40; decide) (by decide) ge.zero ge.two rfl ex (wordAt W 2)
    (wordAt W 25) (wordAt W 26)
  have ff := fe.trans (kf.mono (by decide))
  have fm := (kf 81 (by decide)).trans ((ke 81 (by decide)).trans ((kd 81 (by decide)).trans cm))
  let z := evalBlock totalOps f
  obtain ⟨p₆,kz,zc⟩ := total_ops f (g.keep ff) room W fm ((kf 82 (by decide)).trans ec) fp
  have fz := ff.trans (kz.mono (by decide))
  have gz := g.keep fz
  obtain ⟨u,l,last,b₇,ku,out⟩ := clog_path (81:Reg) (32:Reg) z (Th.calls n S) (Th.calls_pos n S)
    (by decide) (by decide) (by decide) room gz.zero gz.one gz.two zc (wordAt W 34)
  refine ⟨u,_,head.seq (p₁.seq (p₂.seq (p₃.seq (p₄.seq (p₅.seq (p₆.seq (last.seq (Steps.skip w u)))))))),
    ?_,fz.trans (ku.mono (by decide)),out⟩
  rw [show (7:ℕ).size=3 by decide] at b₁
  rw [show (128:ℕ).size=8 by decide] at b₃
  change 1+(i+(6+(j+(5+(k+(8+(l+0))))))) ≤ _
  omega

end LinftySVP.Layered.Main.Impl.Prime.Prepare.Budget
