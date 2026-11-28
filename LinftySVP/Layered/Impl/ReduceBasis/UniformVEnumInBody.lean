import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInEngine

/-! The complete `Enum.body` in the window of `enumBudget`, reduced to the
two large kernels (CVPP and the table phase). The address setup is proved
here; frames and exits are those of the published rbu fragments. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open UniformPrepared (FragmentIn)
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

/-- Real runs in every window of height `T` and operand width `X`. -/
def RunsW (t : Text) (P : Memory → Prop) (T X : ℕ) : Prop :=
  ∀ w : Window, T ≤ w.hi → X ≤ (w.env 0).width → ∀ u, P u → ∃ v k, Steps w t u v k

theorem RunsW.withFragment {t P T X D Q} (r : RunsW t P T X) (old : Fragment t D P Q) : FragW t D P Q T X :=
  fun w a b u hu => by
    obtain ⟨v,k,st⟩ := r w a b u hu
    obtain ⟨B,h⟩ := old
    obtain ⟨v',k',st',_,fr,q⟩ := h B.window B.fits_window u hu
    obtain rfl : v=v' := uniqueMemory st st'
    exact ⟨v,k,st,fr,q⟩

theorem RunsW.weaken {t P P' T X} (r : RunsW t P T X) (pre : ∀ u, P' u → P u) : RunsW t P' T X :=
  fun w a b u hu => r w a b u (pre u hu)

theorem FragW.runs {t D P Q T X} (f : FragW t D P Q T X) : RunsW t P T X := fun w a b u hu => by
  obtain ⟨v,k,st,_⟩ := f w a b u hu
  exact ⟨v,k,st⟩

theorem RunsW.block {os : Ops} {P T X} (safe : ∀ w : Window, T ≤ w.hi → X ≤ (w.env 0).width → ∀ u, P u → safeBlock w os u) :
    RunsW (Layered.block os) P T X := fun w a b u hu => ⟨_,_,Steps.block os (safe w a b u hu)⟩

/-- Address layout facts of the call window. -/
theorem past_facts (zp m d : ℕ) :
    zp+d+2*m+d+2^d*(d+1)+2^d*d=Enum.past zp m d ∧ 2^d ≤ 2^d*(d+1) := by
  refine ⟨by unfold Enum.past Enum.valuesBase Enum.firstSlot; ring,Nat.le_mul_of_pos_right _ (by omega)⟩

/-- Every nonnegative integer word below the top fits the operand width. -/
theorem int_word {T X : ℕ} (addrW : T.size ≤ X) {w : Window} (hX : X ≤ (w.env 0).width) {z : ℤ}
    (h0 : 0 ≤ z) (h1 : z ≤ T) : bits z ≤ (w.env 0).width := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact word_le addrW hX (by omega)

/-- The counter and power words fit from their value width alone. -/
theorem powerTwoW (arg dst : R) (n T X : ℕ) (dh : 52 < dst.val) (ad : arg.val ≠ dst.val)
    (cap : 257 ≤ T) (powW : n + 1 ≤ X) :
    FragW (powerTwo arg dst) {52, dst.val, ctl}
      (fun u => u arg.val = (n : ℤ) ∧ Literals u)
      (fun v => v dst.val = ((2 ^ n : ℕ) : ℤ)) T X := by
  let D : Finset ℕ := {52, dst.val, ctl}
  let I (k : ℕ) (u : Memory) := u 52 = ((n - k : ℕ) : ℤ) ∧ u dst.val = ((2 ^ k : ℕ) : ℤ) ∧ Literals u ∧ k ≤ n
  have dl := dst.isLt
  have n52 : 52 ≠ dst.val := by omega
  have n44 : 44 ≠ dst.val := by omega
  have n45 : 45 ≠ dst.val := by omega
  have n46 : 46 ≠ dst.val := by omega
  have dctl : dst.val ≠ ctl := by change _ ≠ 256; omega
  have wpow {k : ℕ} (hk : k ≤ n) : (2 ^ k).size ≤ X := by rw [Nat.size_pow]; omega
  have wnat {k : ℕ} (hk : k ≤ n) : k.size ≤ X := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have init : FragW (Layered.block [.const dst 1, mov 52 arg]) D
      (fun u => u arg.val = (n : ℤ) ∧ Literals u) (I 0) T X := by
    apply FragW.block
    · intro w hT hX u ⟨ha, lit⟩
      have hi := cap.trans hT
      have wn : addressBits n ≤ (w.env 0).width := (wnat le_rfl).trans hX
      have w1 : bits (1 : ℤ) ≤ (w.env 0).width := (by decide : bits (1 : ℤ) = 1) ▸ ((by omega : 1 ≤ X).trans hX)
      have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
      have al := arg.isLt
      simp [mov, zero, safeBlock, safeOp, Named.Op.lower, bank, Op.eval, Op.instruction, memoryAddresses,
        operands, Finsupp.update_apply, ad, n44, ha, lit.1, wn, w1, w0]
      all_goals omega
    · intro u ⟨ha, lit⟩
      refine ⟨evalBlock_frame (by simp [D, mov, writesIn, Named.Op.lower, bank, Op.writeAddress]), ?_, ?_, ?_, Nat.zero_le _⟩
      · simp [mov, zero, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, ad, n44, ha, lit.1]
      · simp [mov, zero, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, n52.symm]
      · refine ⟨?_, ?_, ?_⟩ <;> simp [mov, zero, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
          n44, n45, n46, lit.1, lit.2.1, lit.2.2]
  have step (k : ℕ) (lt : 0 < n - k) :
      FragW (Layered.block [.add dst dst dst, dec 52]) D (I k) (I (k + 1)) T X := by
    apply FragW.block
    · intro w hT hX u ⟨c52, cdst, lit, kn⟩
      have hi := cap.trans hT
      have wp : bits (((2 ^ k : ℕ) : ℤ)) ≤ (w.env 0).width := (wpow kn).trans hX
      have wp' : bits ((2 : ℤ) ^ k) ≤ (w.env 0).width := by simpa using wp
      have wr : addressBits (n - k) ≤ (w.env 0).width := (wnat (by omega)).trans hX
      have w1 : bits (1 : ℤ) ≤ (w.env 0).width := (by decide : bits (1 : ℤ) = 1) ▸ ((by omega : 1 ≤ X).trans hX)
      simp [dec, one, safeBlock, safeOp, Named.Op.lower, bank, Op.eval, Op.instruction, memoryAddresses,
        operands, Finsupp.update_apply, n52, n45, c52, cdst, lit.2.1, wp, wp', wr, w1]
      all_goals omega
    · intro u ⟨c52, cdst, lit, kn⟩
      refine ⟨evalBlock_frame (by simp [D, dec, writesIn, Named.Op.lower, bank, Op.writeAddress]), ?_, ?_, ?_, by omega⟩
      · simp [dec, one, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, n52, n45, c52, lit.2.1]; omega
      · simp [dec, one, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply, n52.symm, cdst, pow_succ]; ring
      · refine ⟨?_, ?_, ?_⟩ <;> simp [dec, one, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
          n44, n45, n46, lit.1, lit.2.1, lit.2.2]
  have lp := FragW.loop 52 _ D I (fun v => v dst.val = ((2 ^ n : ℕ) : ℤ))
    (fun k => n - k) (fun k => k + 1) (by simp [D]) cap
    (fun k => wnat (by omega)) (fun _ _ h => h.1)
    (fun _ u h => ⟨by simpa [Finsupp.update_apply, show ctl = 256 from rfl] using h.1,
      by simpa [Finsupp.update_apply, dctl] using h.2.1,
      local_literals ((SameOutside.refl {ctl} u).update (by simp) 1 |>.mono (by decide : ({ctl} : Finset ℕ) ⊆ locals 50)) h.2.2.1,
      h.2.2.2⟩)
    (fun k h => by omega) step
    (fun k u hz h => by
      have ek : k = n := by omega
      subst ek
      simpa [Finsupp.update_apply, dctl] using h.2.1) 0
  exact init.seq (lp.seq (FragW.skip D _ T X))
theorem powerTwoRuns (d T X : ℕ) (cap : 257 ≤ T) (pow : 2^d ≤ T) (dT : d ≤ T) (addrW : T.size ≤ X)
    (P : Memory → Prop) (dim : ∀ u, P u → u rank.val=(d : ℤ)) (lit : ∀ u, P u → Literals u) :
    RunsW (powerTwo rank slots) P T X := by
  have valW : d + 1 ≤ X := by
    simpa only [Nat.size_pow] using (Nat.size_le_size pow).trans addrW
  exact (powerTwoW rank slots d T X (by decide) (by decide) cap valW).runs.weaken
    (fun u h => ⟨dim u h, lit u h⟩)

theorem addressesRuns {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp T X : ℕ)
    (lay : Walk.Arrangement B V p s tp vp zp (zp+d)) (topT : Enum.past zp m d ≤ T) (addrW : T.size ≤ X) :
    RunsW Enum.addresses (fun a => Face.Input B t V p s tp vp a ∧ a arena.val=(zp : ℤ)) T X := by
  obtain ⟨e,big⟩ := past_facts zp m d
  have hz := lay.above
  have cap : 257 ≤ T := by omega
  have q0 : (0:ℤ) ≤ 2^d*d := by positivity
  have q1 : (0:ℤ) ≤ 2^d := by positivity
  have q2 : (0:ℤ) ≤ 2^d*((d:ℤ)+1) := by positivity
  have c1 : (0:ℤ) ≤ zp := by positivity
  have c2 : (0:ℤ) ≤ d := by positivity
  have c3 : (0:ℤ) ≤ m := by positivity
  have eT : (zp:ℤ)+d+2*m+d+2^d*(d+1)+2^d*d ≤ T := by
    have : ((zp+d+2*m+d+2^d*(d+1)+2^d*d : ℕ) : ℤ) ≤ T := by exact_mod_cast (e ▸ topT)
    push_cast at this; linarith
  let D := Enum.prepRegs
  let P1 (a : Memory) := Face.Input B t V p s tp vp a ∧ a trial.val=((zp+d+2*m : ℕ) : ℤ)
  let P2 (a : Memory) := P1 a ∧ a slots.val=((2^d : ℕ) : ℤ)
  have buf : FragW buffers D (fun a => Face.Input B t V p s tp vp a ∧ a arena.val=(zp : ℤ)) P1 T X := by
    have r : RunsW buffers (fun a => a arena.val=(zp : ℤ) ∧ a rows.val=(m : ℤ) ∧ a rank.val=(d : ℤ) ∧ Literals a) T X := by
      apply RunsW.block
      intro w hT hX u h
      obtain ⟨ar,rw,rk,lit⟩ := h
      change u 168=_ at ar; change u 160=_ at rw; change u 161=_ at rk
      have rdz {z : ℤ} (h0 : 0 ≤ z) (h1 : z ≤ T) := int_word addrW hX h0 h1
      have rda {n : ℕ} (h : n ≤ T) : addressBits n ≤ (w.env 0).width := word_le addrW hX h
      simp [buffers,mov,zero,current,MV.residual,aux,trial,arena,rows,rank,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,
        Op.instruction,memoryAddresses,operands,Finsupp.update_apply,ar,rw,rk,lit.1]
      all_goals repeat' apply And.intro
      all_goals first | omega | exact rda (by omega) | (apply rdz <;> push_cast <;> first | omega | linarith)
    apply ((r.withFragment (UniformVEnum.buffersU zp m d)).weaken (fun a h => ⟨h.2,h.1.matrix.height,h.1.matrix.columns,
      h.1.literals⟩) (fun _ => id)).retain (by decide)
    intro a b h fr q
    exact ⟨CVP.keep_input h.1 fr (by decide) (by decide),q.2.2⟩
  have pw : FragW (powerTwo rank slots) D P1 P2 T X := by
    have r := powerTwoRuns d T X cap (by omega) (by omega) addrW P1 (fun _ h => h.1.matrix.columns) (fun _ h => h.1.literals)
    apply ((r.withFragment (UniformPreparedVector.powerTwoU rank slots d P1 (fun _ h => h.1.matrix.columns)
      (fun _ h => h.1.literals) (by decide) (by decide))).retain (by decide))
    intro a b h fr q
    exact ⟨⟨CVP.keep_input h.1 fr (by decide) (by decide),(fr _ (by decide)).trans h.2⟩,q⟩
  have fin : FragW (Layered.block [.add table trial rank,.add addr rank one,.mul addr slots addr,.add Enum.output table addr])
      D P2 (fun _ => True) T X := by
    apply FragW.block
    · intro w hT hX u h
      have tr := h.1.2; have rk := h.1.1.matrix.columns; have sl := h.2; have lit := h.1.1.literals
      change u 171=_ at tr; change u 161=_ at rk; change u 187=_ at sl
      have rdz {z : ℤ} (h0 : 0 ≤ z) (h1 : z ≤ T) := int_word addrW hX h0 h1
      have rda {n : ℕ} (h : n ≤ T) : addressBits n ≤ (w.env 0).width := word_le addrW hX h
      simp [table,trial,rank,addr,one,slots,Enum.output,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,
        Op.instruction,memoryAddresses,operands,Finsupp.update_apply,tr,rk,sl,lit.2.1]
      all_goals repeat' apply And.intro
      all_goals first | omega | exact rda (by omega) | (apply rdz <;> push_cast <;> first | omega | linarith)
    · intro u _
      exact ⟨evalBlock_frame (by simp [D,Enum.prepRegs,table,addr,Enum.output,writesIn,Named.Op.lower,bank,Op.writeAddress]),trivial⟩
  exact (buf.seq (pw.seq (fin.seq (FragW.skip D _ T X)))).runs

theorem RunsW.after {a t D P Q T X} (f : FragW a D P Q T X) (g : RunsW t Q T X) : RunsW (.seq a t) P T X :=
  fun w x y u hu => by
    obtain ⟨v,k,st,_,q⟩ := f w x y u hu
    obtain ⟨z,j,st'⟩ := g w x y v q
    exact ⟨z,k+j,st.seq st'⟩

theorem RunsW.thenSkip {t P T X} (r : RunsW t P T X) : RunsW (.seq t .skip) P T X := fun w x y u hu => by
  obtain ⟨v,k,st⟩ := r w x y u hu
  exact ⟨v,k+0,st.seq (Steps.skip w v)⟩

/-- `Enum.body` from its two large kernels, in any window above the arena. -/
theorem bodyRuns {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp ops pk T X : ℕ)
    (lay : Walk.Arrangement B V p s tp vp zp (zp+d)) (topT : Enum.past zp m d ≤ T) (addrW : T.size ≤ X)
    (cvp : RunsW CVP.body (UniformVEnum.CVPInput B t V p s tp vp zp (zp+d) ops pk) T X)
    (tab : RunsW Enum.fromCurrent (UniformVEnum.FromInput B t V p s tp vp zp (zp+d+2*m) (Enum.firstSlot zp m d)
      (Enum.valuesBase zp m d (2^d)) (C5.cvp B V t).out (ops+(C5.cvp B V t).localOps) (max pk (C5.cvp B V t).peak)) T X) :
    RunsW Enum.body (enumPre B t V p s tp vp zp ops pk) T X := by
  let dp := zp+d+2*m
  let tb := Enum.firstSlot zp m d
  let out := Enum.valuesBase zp m d (2^d)
  let C := C5.cvp B V t
  let QA (b : Memory) := Enum.Frame B t V p s tp vp zp dp tb (2^d) b ∧ b MV.residual.val=((zp+d : ℕ) : ℤ) ∧
    b Enum.output.val=(out : ℤ) ∧ Ledger b ops pk
  have A : FragW Enum.addresses Enum.prepRegs (enumPre B t V p s tp vp zp ops pk) QA T X := by
    apply ((addressesRuns B t V p s tp vp zp T X lay topT addrW).withFragment
      (UniformVEnum.addressesU B t V p s tp vp zp lay)).weaken (P' := enumPre B t V p s tp vp zp ops pk)
      (fun _ h => ⟨h.1,h.2.1⟩) (fun _ => id) |>.retain (by rfl)
    intro a b h fr q
    exact ⟨q.1,q.2.1,q.2.2,h.2.2.keep fr (by decide) (by decide)⟩
  let QC (c : Memory) := Enum.Frame B t V p s tp vp zp dp tb (2^d) c ∧ CoeffAt c zp C.out ∧
    c Enum.output.val=(out : ℤ) ∧ Ledger c (ops+C.localOps) (max pk C.peak)
  have Cw : FragW CVP.body (CVP.writes m d zp (zp+d)) QA QC T X := by
    apply ((cvp.withFragment (UniformVEnum.cvpU B t V p s tp vp zp (zp+d) ops pk lay)).weaken (P' := QA)
      (fun _ h => ⟨h.1.input,h.1.currentPtr,h.2.1,h.2.2.2⟩) (fun _ => id)).retain (by rfl)
    intro a c h bc answer
    have reg (q : R) (free : q.val∉CVP.regs) : c q.val=a q.val := bc q.val (by
      have hi := lay.above; have := q.isLt; simp [CVP.writes,words,free]; omega)
    exact ⟨⟨answer.2.2,h.1.layout,h.1.ordered,(reg current (by decide)).trans h.1.currentPtr,
      (reg trial (by decide)).trans h.1.trialPtr,(reg table (by decide)).trans h.1.tablePtr,
      (reg slots (by decide)).trans h.1.cap⟩,answer.1,(reg Enum.output (by decide)).trans h.2.2.1,answer.2.1⟩
  have F : RunsW (.seq Enum.fromCurrent .skip) QC T X :=
    (tab.weaken (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩)).thenSkip
  exact RunsW.after A (RunsW.after Cw F)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
