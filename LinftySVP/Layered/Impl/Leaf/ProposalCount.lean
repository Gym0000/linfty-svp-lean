import LinftySVP.Layered.Impl.Leaf.ParameterMath

/-! Power, ceiling and canonical retention pair in the physical bank. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Parameters

open Algorithm Structured Model Kit ReduceBasis

private def powerSetup (src : Fin 256) : Ops :=
  [.const 44 0,.add 40 src 44,.add 41 27 44]

def powerFrom (src : Fin 256) : Text := .seq (block (powerSetup src)) Prime.Prepare.power
def powerWrites : Finset ℕ := insert 44 Prime.Prepare.powerCells

private def saveProduct : Ops := [.mul 126 42 74]
private def arrange : Ops := [.add 20 126 44,.add 21 42 44]
private def scaleDen : Ops := [.mul 21 21 66]

def countCode : Text := .seq (powerFrom 124) (.seq (block saveProduct)
  (.seq (powerFrom 82) (.seq (block arrange) (.seq ceilCode
    (.seq (block scaleDen) Normalize.code)))))

def countWrites : Finset ℕ :=
  powerWrites ∪ {126,20,21} ∪ ceilWrites ∪ Normalize.writes

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "count_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    powerSetup,saveProduct,arrange,scaleDen,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_union,ite_true,ite_false,add_zero, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

theorem power_from_path {w : Window} {m : Memory} {b n : ℕ}
    (src : Fin 256) (separate : 44 < src.val)
    (base : m src.val = b) (exponent : m 27 = n) (two : m 4 = 2)
    (bp : 0 < b) (nw : bits (n : ℤ) ≤ (w.env 0).width)
    (bw : bits (b : ℤ) ≤ (w.env 0).width)
    (outw : bits ((b^n : ℕ) : ℤ) ≤ (w.env 0).width) (room : ctl < w.hi) :
    ∃ u k, Steps w (powerFrom src) m u k ∧ k ≤ 7+9*n.size ∧
      SameOutside powerWrites m u ∧ u 42 = (b^n : ℕ) ∧ u 44 = 0 := by
  have room' : 256 < w.hi := room
  have cap := src.isLt
  have ne : src.val ≠ 44 := by omega
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have frame : SameOutside powerWrites m (evalBlock (powerSetup src) m) := by
    apply evalBlock_frame
    unfold powerWrites Prime.Prepare.powerCells
    count_eval
  let t := evalBlock (powerSetup src) m
  have base' : t 40 = b := by dsimp [t]; count_eval
  have exp' : t 41 = n := by dsimp [t]; count_eval
  have two' : t 4 = 2 := (frame 4 (by decide)).trans two
  have z : t 44 = 0 := by dsimp [t]; count_eval
  obtain ⟨u,k,go,cap,keep,out⟩ := Prime.Prepare.power_path b n t room' (by omega) outw nw two' base' exp'
  exact ⟨u,3+k,(Steps.block _ (by count_eval)).seq go,by omega,
    frame.trans (keep.mono (Finset.subset_insert ..)),out,(keep 44 (by decide)).trans z⟩

private theorem save_path {w : Window} {m : Memory} {p N : ℕ}
    (a : m 42 = p) (b : m 74 = N) (room : ctl < w.hi)
    (wa : bits (p : ℤ) ≤ (w.env 0).width) (wb : bits (N : ℤ) ≤ (w.env 0).width) :
    let t := evalBlock saveProduct m
    Steps w (block saveProduct) m t 1 ∧ SameOutside {126} m t ∧ t 126 = (N*p : ℕ) := by
  have room' : 256 < w.hi := room
  refine ⟨Steps.block _ (by count_eval),evalBlock_frame (by count_eval),?_⟩
  simp only [Nat.cast_mul]
  count_eval
  ring

private theorem pair_path {w : Window} {m : Memory} {p q : ℕ}
    (a : m 126 = p) (b : m 42 = q) (z : m 44 = 0)
    (room : ctl < w.hi) (wa : bits (p : ℤ) ≤ (w.env 0).width) (wb : bits (q : ℤ) ≤ (w.env 0).width) :
    let t := evalBlock arrange m
    Steps w (block arrange) m t 2 ∧ SameOutside {20,21} m t ∧ t 20 = p ∧ t 21 = q := by
  have room' : 256 < w.hi := room
  have zero : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  refine ⟨Steps.block _ (by count_eval),evalBlock_frame (by count_eval),?_,?_⟩ <;> count_eval

private theorem den_path {w : Window} {m : Memory} {q : ℕ} {v : ℤ}
    (a : m 21 = q) (b : m 66 = v) (room : ctl < w.hi)
    (wa : bits (q : ℤ) ≤ (w.env 0).width) (wb : bits v ≤ (w.env 0).width) :
    let t := evalBlock scaleDen m
    Steps w (block scaleDen) m t 1 ∧ SameOutside {21} m t ∧ t 21 = (q : ℤ)*v := by
  have room' : 256 < w.hi := room
  refine ⟨Steps.block _ (by count_eval),evalBlock_frame (by count_eval),?_⟩
  count_eval

private theorem normalized {w : Window} {m : Memory} {p q B : ℕ}
    (rawP : m 20 = p) (rawQ : m 21 = q) (pos : 0 < q)
    (wp : bits (p : ℤ) ≤ B) (wq : bits (q : ℤ) ≤ B)
    (room : ctl < w.hi) (fit : 2*B+2 ≤ (w.env 0).width) :
    let v := (p : ℚ)/q
    let L := ⌈v⌉₊
    ∃ u k, Steps w (.seq ceilCode (.seq (block scaleDen) Normalize.code)) m u k ∧
      k ≤ 40+30*(2*B+2) ∧
      SameOutside (ceilWrites ∪ {21} ∪ Normalize.writes) m u ∧
      u 66 = (L : ℤ) ∧ Rational.Pair u 10 (v/L) ∧ Rational.Width (v/L) (2*B+2) := by
  let v : ℚ := (p : ℚ)/q
  let L := ⌈v⌉₊
  have cast_eq : (L : ℤ) = ⌈((p : ℤ) : ℚ)/(q : ℤ)⌉ := by
    rw [Int.cast_natCast,Int.cast_natCast]
    exact Int.natCast_ceil_eq_ceil (by (dsimp [v]; positivity))
  obtain ⟨ce,keep,ceiling,cw⟩ := ceil_path rawP rawQ (by exact_mod_cast pos) wp wq room (by omega)
  have ceil' := ceiling.trans cast_eq.symm
  have den' := (keep 21 (by decide)).trans rawQ
  have wc : bits (L : ℤ) ≤ B+1 := ceil' ▸ cw
  obtain ⟨den,keep',out⟩ := den_path den' ceil' room (wq.trans (by omega)) (wc.trans (by omega))
  have num := (keep' 20 (by decide)).trans ((keep 20 (by decide)).trans rawP)
  have dw : bits ((q : ℤ)*(L : ℤ)) ≤ 2*B+2 :=
    (Random.bits_mul_le _ _).trans (by have := ceil' ▸ cw; omega)
  obtain ⟨u,k,go,kb,frame,un,ud,wn,wd⟩ := Normalize.run _ _ num out (2*B+2)
    (wp.trans (by omega)) dw (by omega) room fit
  have ratio : (((p : ℤ) : ℚ)/((q : ℤ)*(L : ℤ) : ℤ)) = v/L := by
    simp [v,div_div]
  rw [ratio] at un ud
  refine ⟨u,4+(1+k),ce.seq (den.seq go),by omega,
    (keep.union_trans keep').union_trans frame,(frame 66 (by decide)).trans ?_,
    ⟨un,ud⟩,⟨un ▸ wn,ud ▸ wd⟩⟩
  exact (keep' 66 (by decide)).trans ceil'

structure CountArgs {n : ℕ} (d : GridData n) (m : Memory) : Prop where
  dim : m 27 = n
  two : m 4 = 2
  intensity : m 74 = N n
  original : m 82 = widthNum n (treeDepth n)
  padded : m 124 = paddedNum n (treeDepth n)

structure CountWidths (n B : ℕ) : Prop where
  dim : bits (n : ℤ) ≤ B
  intensity : bits (N n : ℤ) ≤ B
  original : bits (widthNum n (treeDepth n) : ℤ) ≤ B
  padded : bits (paddedNum n (treeDepth n) : ℤ) ≤ B
  paddedPower : bits ((paddedNum n (treeDepth n)^n : ℕ) : ℤ) ≤ B
  countNumerator : bits (countNum n (treeDepth n) : ℤ) ≤ B
  countDenominator : bits (countDen n (treeDepth n) : ℤ) ≤ B

/-- Compute both powers, count the exact number of proposals and normalize
the truncated Bernoulli parameter in the same physical path. -/
theorem count_path {w : Window} {m : Memory} {n B : ℕ} {d : GridData n}
    (args : CountArgs d m) (width : CountWidths n B) (hn : 0 < n) (he : 0 < d.ell)
    (room : ctl < w.hi) (fit : 2*B+2 ≤ (w.env 0).width) :
    ∃ u k, Steps w countCode m u k ∧ k ≤ 60+18*n.size+30*(2*B+2) ∧
      SameOutside countWrites m u ∧ u 66 = (⌈proposals d⌉₊ : ℤ) ∧
      Rational.Pair u 10 (retention d) ∧ Rational.Width (retention d) (2*B+2) := by
  let j := treeDepth n
  have wp : 0 < widthNum n j := by unfold widthNum; positivity
  have wq : 0 < paddedNum n j := by unfold paddedNum; omega
  have narrow : B ≤ (w.env 0).width := by omega
  obtain ⟨v,i,f,fc,keep,vOut,_⟩ := power_from_path 124 (by decide) args.padded args.dim args.two wq
    (width.dim.trans narrow) (width.padded.trans narrow) (width.paddedPower.trans narrow) room
  obtain ⟨g,keep',prod⟩ := save_path vOut ((keep 74 (by decide)).trans args.intensity) room
    (width.paddedPower.trans narrow) (width.intensity.trans narrow)
  let x := evalBlock saveProduct v
  have stable (r : ℕ) (raw : r ∉ powerWrites) (loc : r ∉ ({126} : Finset ℕ)) : x r = m r :=
    (keep' r loc).trans (keep r raw)
  obtain ⟨y,k,h,hc,frame,yOut,yZero⟩ := power_from_path 82 (by decide)
    ((stable 82 (by decide) (by decide)).trans args.original)
    ((stable 27 (by decide) (by decide)).trans args.dim)
    ((stable 4 (by decide) (by decide)).trans args.two) wp
    (width.dim.trans narrow) (width.original.trans narrow) (width.countDenominator.trans narrow) room
  obtain ⟨pair,frame',p,q⟩ := pair_path ((frame 126 (by decide)).trans prod) yOut yZero room
    (width.countNumerator.trans narrow) (width.countDenominator.trans narrow)
  obtain ⟨u,l,finish,lb,last,ceil,canon,word⟩ := normalized p q (pow_pos wp _)
    width.countNumerator width.countDenominator room fit
  have ratio := proposals_ratio d hn he
  unfold countNum countDen at ratio
  rw [← ratio] at ceil canon word
  exact ⟨u,i+(1+(k+(2+l))),f.seq (g.seq (h.seq (pair.seq finish))),by omega,
    ((((keep.mono (by decide : powerWrites ⊆ countWrites)).trans (keep'.mono (by decide))).trans
      (frame.mono (by decide))).trans (frame'.mono (by decide))).trans (last.mono (by decide)),
    ceil,canon,word⟩

end LinftySVP.Layered.Main.Impl.Leaf.Parameters
