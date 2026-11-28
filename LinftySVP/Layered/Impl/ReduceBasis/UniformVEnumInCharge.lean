import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInScore

/-! Window execution of the shared ledger charge and of the rational
comparison `qlt`, with explicit operand widths. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
set_option linter.unusedSimpArgs false

theorem bits_mul_le (a b : ℤ) : bits (a*b) ≤ bits a+bits b := by
  unfold bits FasterSVP.RAM.bits
  rw [Int.natAbs_mul]
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)

theorem bits_sub_le (a b : ℤ) (k : ℕ) (ha : bits a ≤ k) (hb : bits b ≤ k) : bits (a-b) ≤ k+1 := by
  unfold bits FasterSVP.RAM.bits at *
  apply Nat.size_le.mpr
  have h1 := Nat.size_le.mp ha
  have h2 := Nat.size_le.mp hb
  have tri : (a-b).natAbs ≤ a.natAbs+b.natAbs := by omega
  rw [pow_succ]; omega

theorem bits_le_size {z : ℤ} {n : ℕ} (h : z.natAbs ≤ n) : bits z ≤ n.size := Nat.size_le_size h

theorem qltW {yes no : Text} {D : Finset ℕ} {P Q : Memory → Prop} (a b : R) (x y : ℚ) (K T X : ℕ)
    (aa : (a+1).val=a.val+1) (bb : (b+1).val=b.val+1) (ah : 49<a.val) (bh : 49<b.val) (cap : 257 ≤ T)
    (hx : Rational.Width x K) (hy : Rational.Width y K) (kx : 2*K+1 ≤ X)
    (left : ∀ u, P u → Rational.Pair u a.val x) (right : ∀ u, P u → Rational.Pair u b.val y)
    (hD : ({47,48,49} : Finset ℕ) ⊆ D) (hc : ctl∈D)
    (stable : ∀ u v, P u → SameOutside {47,48,49} u v → P v) (stableQ : ∀ u, Q u → Q (u.update ctl 1))
    (Y : x<y → FragW yes D P Q T X) (N : ¬x<y → FragW no D P Q T X) : FragW (MV.qlt a b yes no) D P Q T X := by
  let os : Ops := [.mul addr a (b+1),.mul aux b (a+1),.sub flag aux addr]
  let z := y.num*(x.den : ℤ)-x.num*(y.den : ℤ)
  have eq : 0<z ↔ x<y := by rw [Rat.lt_iff]; dsimp [z]; omega
  have m1 : bits (x.num*(y.den : ℤ)) ≤ 2*K := (bits_mul_le _ _).trans (by have := hx.num; have := hy.den; omega)
  have m2 : bits (y.num*(x.den : ℤ)) ≤ 2*K := (bits_mul_le _ _).trans (by have := hy.num; have := hx.den; omega)
  have m3 : bits z ≤ 2*K+1 := bits_sub_le _ _ _ m2 m1
  have first : FragW (Layered.block os) D P (fun v => P v ∧ v flag.val=z) T X := by
    apply FragW.block
    · intro w hT hX u h
      have l := left u h; have r := right u h
      have hi : 257 ≤ w.hi := cap.trans hT
      have nx := hx.num; have dx := hx.den; have ny := hy.num; have dy := hy.den
      have dx' : addressBits x.den ≤ K := hx.den
      have dy' : addressBits y.den ≤ K := hy.den
      have m3' : bits (y.num*(x.den : ℤ)-x.num*(y.den : ℤ)) ≤ 2*K+1 := m3
      have a47 : a.val≠47 := by omega
      have a48 : a.val≠48 := by omega
      have b47 : b.val≠47 := by omega
      have b48 : b.val≠48 := by omega
      have a47' : (a+1).val≠47 := by omega
      have a48' : (a+1).val≠48 := by omega
      have b47' : (b+1).val≠47 := by omega
      have b48' : (b+1).val≠48 := by omega
      simp (disch := omega) [os,addr,aux,flag,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
        memoryAddresses,operands,Finsupp.update_apply,aa,bb,l.num,l.den,r.num,r.den,a47,a48,b47,b48,a47',a48',b47',b48']
      all_goals repeat' apply And.intro
      all_goals omega
    · intro u h
      have l := left u h; have r := right u h
      have fr : SameOutside {47,48,49} u (evalBlock os u) := evalBlock_frame
        (by simp [os,addr,aux,flag,writesIn,Named.Op.lower,bank,Op.writeAddress])
      refine ⟨fr.mono hD,stable u _ h fr,?_⟩
      simp (disch := omega) [os,z,addr,aux,flag,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
        aa,bb,l.num,l.den,r.num,r.den]
      split_ifs <;> omega
  apply first.seq
  apply FragW.branch (x := z) cap (m3.trans kx) (fun _ h => h.2) hc stableQ
  · intro pos; exact (Y (eq.mp pos)).weaken (fun _ h => h.1) (fun _ => id)
  · intro off; exact (N (fun h => off (eq.mpr h))).weaken (fun _ h => h.1) (fun _ => id)

theorem arithmeticFee_input_le (n : ℕ) : n ≤ arithmeticFee n := by
  have := Nat.le_self_pow (n := 8) (by decide) (n + 2)
  unfold arithmeticFee
  omega

theorem chargeW (n ops pk F T X : ℕ) (cap : 257 ≤ T) (tot : ops+arithmeticFee n ≤ F) (FX : F.size ≤ X)
    (pkX : pk.size ≤ X) (P : Memory → Prop) (arg : ∀ u, P u → u widthArg.val=(n : ℤ))
    (old : ∀ u, P u → Ledger u ops pk) (lit : ∀ u, P u → Literals u) :
    FragW charge billWrites P (fun v => Ledger v (ops+arithmeticFee n) (max pk n)) T X := by
  apply FragW.ofRunsSpec _ (fun u h => charge_path u n ops pk (arg u h) (old u h) (lit u h))
  have fee : arithmeticFee n=64*(n+2)^8 := rfl
  have p2 : (n+2)^2 ≤ (n+2)^8 := Nat.pow_le_pow_right (by omega) (by omega)
  have p4 : (n+2)^4 ≤ (n+2)^8 := Nat.pow_le_pow_right (by omega) (by omega)
  have p1 : n+2 ≤ (n+2)^2 := by nlinarith
  have nX : n.size ≤ X := (Nat.size_le_size (show n ≤ F by omega)).trans FX
  let bill : Ops := [.add 126 widthArg two,.mul 126 126 126,.mul 126 126 126,.mul 126 126 126,
    .const 127 64,.mul 126 126 127,.add ledger ledger 126]
  let Q1 (v : Memory) := v widthArg.val=(n : ℤ) ∧ v peak.val=(pk : ℤ) ∧ Literals v
  have b1 : FragW (Layered.block bill) {126,127,216} P Q1 T X := by
    apply FragW.block
    · intro w hT hX u h
      have a1 : u 154=(n : ℤ) := arg u h
      have l1 := lit u h
      have o1 : u 216=(ops : ℤ) := (old u h).1
      have rdz {z : ℤ} (h0 : 0 ≤ z) (h1 : z ≤ (F : ℤ)) : bits z ≤ (w.env 0).width := int_word FX hX h0 h1
      have rda {k : ℕ} (hk : k ≤ F) : addressBits k ≤ (w.env 0).width := word_le FX hX hk
      have Fz : ((ops : ℤ)+64*((n : ℤ)+2)^8) ≤ F := by exact_mod_cast (fee ▸ tot)
      have c2 : ((n : ℤ)+2)^2 ≤ ((n : ℤ)+2)^8 := by exact_mod_cast p2
      have c4 : ((n : ℤ)+2)^4 ≤ ((n : ℤ)+2)^8 := by exact_mod_cast p4
      have c1 : ((n : ℤ)+2) ≤ ((n : ℤ)+2)^2 := by exact_mod_cast p1
      have o0 : (0:ℤ) ≤ ops := by positivity
      simp [bill,two,ledger,widthArg,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
        operands,Finsupp.update_apply,a1,l1.2.2,o1]
      all_goals repeat' apply And.intro
      all_goals first | omega | exact rda (by omega) | (apply rdz <;> first | positivity | nlinarith)
    · intro u h
      refine ⟨evalBlock_frame (by simp [bill,ledger,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_,?_,?_⟩
      · have a1 : u 154=(n : ℤ) := arg u h
        simp [bill,two,ledger,widthArg,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,a1]
      · have k1 : u 217=(pk : ℤ) := (old u h).2
        simp [bill,two,ledger,peak,widthArg,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,k1]
      · have l := lit u h
        refine ⟨?_,?_,?_⟩ <;> simp [bill,two,ledger,widthArg,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
          l.1,l.2.1,l.2.2]
  have cmpW : bits ((n : ℤ)-pk) ≤ X := by
    rcases le_total n pk with h|h
    · exact (bits_le_size (n := pk) (by omega)).trans pkX
    · exact (bits_le_size (n := n) (by omega)).trans nX
  have s2 : FragW (op (.sub flag widthArg peak)) {47} Q1 (fun v => Q1 v ∧ v flag.val=(n : ℤ)-pk) T X := by
    apply FragW.atom _ (by simp [Named.Op.lower])
    · intro w hT hX u h
      have hi : 257 ≤ w.hi := cap.trans hT
      have a1 : u 154=(n : ℤ) := h.1
      have k1 : u 217=(pk : ℤ) := h.2.1
      simp [flag,widthArg,peak,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,a1,k1,
        show addressBits n ≤ _ from nX.trans hX,show addressBits pk ≤ _ from pkX.trans hX,cmpW.trans hX]
      omega
    · intro u h
      have a1 : u 154=(n : ℤ) := h.1
      have k1 : u 217=(pk : ℤ) := h.2.1
      have fr : SameOutside {47} u ((Named.Op.sub flag widthArg peak).lower bank 0 |>.eval u false) := by
        simpa [flag,Named.Op.lower,bank,Op.eval] using SameOutside.update_singleton u 47 _
      refine ⟨fr,⟨(fr 154 (by decide)).trans a1,(fr 217 (by decide)).trans k1,
        local_literals (fr.mono (by decide : ({47} : Finset ℕ) ⊆ locals 50)) h.2.2⟩,?_⟩
      simp [flag,widthArg,peak,Named.Op.lower,bank,Op.eval,a1,k1]
  have s3 : FragW (.ifPos flag (op (mov peak widthArg)) .skip) billWrites (fun v => Q1 v ∧ v flag.val=(n : ℤ)-pk)
      (fun _ => True) T X := by
    apply FragW.branch (x := (n : ℤ)-pk) cap cmpW (fun _ h => h.2) (by decide) (fun _ _ => trivial)
    · intro _
      apply FragW.atom _ (by simp [mov,Named.Op.lower])
      · intro w hT hX u h
        have hi : 257 ≤ w.hi := cap.trans hT
        have a1 : u 154=(n : ℤ) := h.1.1
        have z1 : u 44=0 := h.1.2.2.1
        simp [mov,zero,widthArg,peak,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,a1,z1]
        all_goals repeat' apply And.intro
        all_goals first | omega | exact Nat.zero_le _ | exact (nX.trans hX)
      · intro u _
        refine ⟨?_,trivial⟩
        simpa [mov,peak,Named.Op.lower,bank,Op.eval,billWrites] using
          (SameOutside.update_singleton u 217 _).mono (by decide : ({217} : Finset ℕ) ⊆ billWrites)
    · intro _
      exact (FragW.skip _ _ T X).weaken (fun _ h => h) (fun _ _ => trivial)
  intro w hT hX u h
  obtain ⟨v,k,st,_⟩ := ((b1.retain (by decide) (fun _ _ _ _ q => q)).seq
    (((s2.retain (by decide) (fun _ _ _ _ q => q)).seq s3).seq (FragW.skip billWrites _ T X))) w hT hX u h
  exact ⟨v,k,st⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
