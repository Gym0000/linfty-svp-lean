import LinftySVP.Layered.Impl.ReduceBasis.TopC5Remaining
import LinftySVP.Layered.Proofs.C5.WidthsExplicitWords

/-! **The C5 row with every width premise discharged.**

The explicit widths of lane cwork (`Proofs/C5/WidthsExplicit*`) discharge
all width premises of the numeric kernels; each kernel runs at its own data
width, polynomial in the widths its round already charges:
- project at `SlideGramSize.gramWidth B` (`gramOperands`, `project_operands_std`);
- apply at `max (width B) (width U)` for the chosen change `U`;
- every suffix core at `SlideSizeBounds.dataWidth` of its basis
  (`suffix_operands_window`, `final_operands_window`);
- embed, the lifted words and the projected words directly in the window.
Every entry costs at least five encoding bits (`width_cells`), so the cubic
kernel counts fit each round's second arithmetic debit and the final debit.
What remains (`C5Remaining`) is only the provider placements, the two
fixed-code frames around the children, and install. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26 Assembly
open SlideMemory (Slice Known Journal reg field scalar change)

/-! ### Width arithmetic -/

/-- Every entry costs at least five encoding bits. -/
theorem width_cells {m d} (A : Mat m d) : 5*(m*d)+m+d+1 ≤ C5.width A := by
  have total := Encoding.size_eq_sum A
  have each : ∀ i j, 5 ≤ (encRat (A i j)).length := by
    intro i j
    rw [Encoding.encRat_length]
    have : 1 ≤ (A i j).den.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero (A i j).den_nz)
    omega
  have sum : 5*(m*d) ≤ ∑ i : Fin m, ∑ j : Fin d, (encRat (A i j)).length := by
    calc 5*(m*d) = ∑ _i : Fin m, ∑ _j : Fin d, 5 := by simp [Finset.sum_const,Finset.card_fin]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => each i j
  unfold C5.width
  omega

/-- The size-reduction data width is cubic in the basis width. -/
theorem dataWidth_le {m d} (B : Mat m d) : SlideSizeBounds.dataWidth B ≤ 2700*(C5.width B+2)^3 := by
  have hw : m+d+1 ≤ C5.width B := by unfold C5.width; omega
  have hm : m ≤ C5.width B := by omega
  have sq : 2*(C5.width B+2)^2 ≤ (C5.width B+2)^3 := by
    rw [pow_succ]; exact Nat.mul_comm 2 _ ▸ Nat.mul_le_mul_left _ (by omega)
  have cube : 8 ≤ (C5.width B+2)^3 := (show 8 = 2^3 by rfl) ▸ Nat.pow_le_pow_left (by omega) 3
  have vol : SlideVolume.volumeWidth B ≤ 6*(C5.width B+2)^2 := by
    unfold SlideVolume.volumeWidth
    have := Nat.mul_le_mul_left (6*C5.width B) (by omega)
    nlinarith
  have inc : SlideSizeBounds.increase B ≤ 90*(C5.width B+2)^2 := by
    unfold SlideSizeBounds.increase SlideGramSize.residualWidth
    nlinarith
  have lim : SlideSizeBounds.limit B ≤ 91*(C5.width B+2)^3 := by
    unfold SlideSizeBounds.limit
    have := Nat.mul_le_mul (show d+1 ≤ C5.width B+2 by omega) inc
    have e : (C5.width B+2)*(90*(C5.width B+2)^2) = 90*(C5.width B+2)^3 := by ring
    have w3 : C5.width B ≤ (C5.width B+2)^3 := by nlinarith
    omega
  unfold SlideSizeBounds.dataWidth SlideGramSize.gramWidth
  omega

theorem widths_down {m W W' X : ℕ} (h : Kern.Widths m W' X) (le : W ≤ W') (one : 1 ≤ W) :
    Kern.Widths m W X where
  one := one
  le := le.trans h.le
  bin := by have := h.bin; omega
  dot := by
    have := Nat.mul_le_mul_left m (show 2*W+1 ≤ 2*W'+1 by omega)
    have := h.dot
    omega
  rnd := by have := h.rnd; omega

theorem gramWidth_pos {m d} (B : Mat m d) : 1 ≤ SlideGramSize.gramWidth B := by
  unfold SlideGramSize.gramWidth; have : 0 < (C5.width B+2)^2 := by positivity
  omega

theorem embed_bits {n r : ℕ} (start : ℕ) (U : Change r) {W : ℕ} (hU : ∀ k l, bits (U k l) ≤ W) (one : 1 ≤ W) :
    ∀ k l, bits (C5.embed (d := n) start U k l) ≤ W := by
  intro k l
  unfold C5.embed
  split_ifs
  · exact hU _ _
  · exact Kern.bits_one.trans_le one
  · simp [FasterSVP.RAM.bits]

/-! ### Explicit counts at three widths -/

theorem projectFee_eq (n d W : ℕ) : projectFee n d W =
    180*(W*d*n^2)+60*(W*d*n)+180*(W*n^3)+120*(W*n^2)+240*(d*n^2)+254*(d*n)+26*d+240*n^3+304*n^2+108*n+90 := by
  simp only [projectFee,copyCost,Kern.blockSteps,Kern.blockBodySteps,Kern.gramSteps,Kern.columnSteps,
    Kern.projSteps,Kern.coefSteps,Kern.axpySteps,Kern.binSteps,Kern.dotSteps,Kern.loopSteps,Kern.fillSteps]
  ring

theorem applyFee_eq (n W : ℕ) : applyFee n W = 60*(W*n^3)+50*n^3+155*n^2+11*n+164 := by
  simp only [applyFee,copyCost,Kern.applySteps,Kern.dotSteps,Kern.loopSteps]
  ring

/-- The four kernels at their own widths stay below `kernelFee` at a common bound. -/
theorem kernel3_le {n d Wp Wa Ws V : ℕ} (hp : Wp ≤ V) (ha : Wa ≤ V) (hs : Ws ≤ V) :
    projectFee n d Wp+Kern.embedSteps n+applyFee n Wa+suffixFee n (Kern.coreSteps n Ws)+50 ≤
      kernelFee n d V+50 := by
  rw [kernelFee_eq,projectFee_eq,applyFee_eq,finalFee_eq]
  have e : Kern.embedSteps n=41*n^2+11*n+23 := by
    simp only [Kern.embedSteps,Kern.embedLoopSteps]; ring
  rw [e]
  have p1 := Nat.mul_le_mul_right (d*n^2) hp
  have p2 := Nat.mul_le_mul_right (d*n) hp
  have p3 := Nat.mul_le_mul_right (n^3) hp
  have p4 := Nat.mul_le_mul_right (n^2) hp
  have a1 := Nat.mul_le_mul_right (n^3) ha
  have s1 := Nat.mul_le_mul_right (n^3) hs
  have s2 := Nat.mul_le_mul_right (n^2) hs
  have q1 : Wp*d*n^2=Wp*(d*n^2) := by ring
  have q2 : Wp*d*n=Wp*(d*n) := by ring
  have q3 : V*d*n^2=V*(d*n^2) := by ring
  have q4 : V*d*n=V*(d*n) := by ring
  rw [q1,q2,q3,q4]
  omega

/-! ### Settlement at the kernels' own widths -/

/-- The arithmetic of a round: all four kernels and the glue at their own
widths fit one arithmetic charge at the four widths of the round. -/
theorem round_arith {n d Wp Wa Ws wB wC wS wU : ℕ} (hn : 1 ≤ n) (hd : d ≤ n)
    (cB : 5*(n*n)+n+n+1 ≤ wB) (cC : 5*(n*n)+n+n+1 ≤ wC) (cS : 5*(n*n)+n+n+1 ≤ wS)
    (hp : Wp ≤ 1024*(wB+2)^2) (ha : Wa ≤ wB+wU) (hs : Ws ≤ 2700*(wC+2)^3) :
    projectFee n d Wp+Kern.embedSteps n+applyFee n Wa+suffixFee n (Kern.coreSteps n Ws)+50 ≤
      arithmeticFee (wB+wC+wS+wU) := by
  obtain ⟨Z,hZdef⟩ : ∃ Z, Z=wB+wC+wS+wU+2 := ⟨_,rfl⟩
  have nn1 : 1 ≤ n*n := Nat.mul_le_mul hn hn
  have nsq := Nat.le_mul_self n
  have hZ : 15*(n*n)+6*n+5 ≤ Z := by omega
  have zb : wB+2 ≤ Z := by omega
  have zc : wC+2 ≤ Z := by omega
  have z0 : 26 ≤ Z := by omega
  have z3 : 1 ≤ Z^3 := Nat.one_le_pow _ _ (by omega)
  have z2 : Z^2 ≤ Z^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have z13 : Z ≤ Z^3 := by
    calc Z = Z*1 := (Nat.mul_one Z).symm
      _ ≤ Z*Z^2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
      _ = Z^3 := by ring
  obtain ⟨V,hV⟩ : ∃ V, V=2700*Z^3 := ⟨_,rfl⟩
  have hp' : Wp ≤ V := by
    have := Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left zb 2); omega
  have ha' : Wa ≤ V := by omega
  have hs' : Ws ≤ V := by
    have := Nat.mul_le_mul_left 2700 (Nat.pow_le_pow_left zc 3); omega
  have k1 := kernel3_le (n := n) (d := d) hp' ha' hs'
  have k2 := kernelFee_le (n := n) (d := d) (W := V) hd
  have cubes : (n+1)^3 ≤ 8*n^3 := by
    have := Nat.pow_le_pow_left (show n+1 ≤ 2*n by omega) 3
    have e : (2*n)^3=8*n^3 := by ring
    omega
  have tri : 225*n^3 ≤ Z^2 := by
    have h1 : 15*n ≤ Z := by omega
    have h2 : 15*(n*n) ≤ Z := by omega
    calc 225*n^3 = (15*n)*(15*(n*n)) := by ring
      _ ≤ Z*Z := Nat.mul_le_mul h1 h2
      _ = Z^2 := by ring
  have big : 17576 ≤ Z^3 := by
    have := Nat.pow_le_pow_left z0 3
    norm_num at this ⊢; omega
  have v1 : V+1 ≤ 2701*Z^3 := by omega
  have s1 : 225*(n+1)^3 ≤ 8*Z^2 := by omega
  have r : 225*(2000*((n+1)^3*(V+1))) ≤ 225*(64*Z^8) := by
    calc 225*(2000*((n+1)^3*(V+1))) = 2000*((225*(n+1)^3)*(V+1)) := by ring
      _ ≤ 2000*((8*Z^2)*(2701*Z^3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul s1 v1)
      _ = 43216000*(Z^2*Z^3) := by ring
      _ ≤ 14400*(Z^3*(Z^2*Z^3)) := by
        have := Nat.mul_le_mul_right (Z^2*Z^3) big
        omega
      _ = 225*(64*Z^8) := by ring
  have r' := Nat.le_of_mul_le_mul_left r (by decide)
  have fee : arithmeticFee (wB+wC+wS+wU)=64*Z^8 := by unfold arithmeticFee; rw [hZdef]
  omega

/-- **Round settlement** with each kernel at its own data width. -/
theorem round_settled3 {n} (B : RationalBasis n) (j : Fin n) (Wp Wa Ws f1 f2 : ℕ)
    (hp : Wp ≤ 1024*(C5.width B+2)^2)
    (ha : Wa ≤ C5.width B+C5.width (intMatrixRat (chosenChange B j)))
    (hs : Ws ≤ 2700*(C5.width (lifted B j)+2)^3)
    (child : f1+f2 ≤ (selectCoeff (projectedBlock B j)).work+
      (C5.install (projectedBlock B j) (selectCoeff (projectedBlock B j)).out).work+
      2*SlideOracleV2.extra (projectedBlock B j)) :
    projectFee n (n-j.val) Wp+Kern.embedSteps n+applyFee n Wa+suffixFee n (Kern.coreSteps n Ws)+50+f1+f2 ≤
      (oneRound B j).work := by
  have model := round_work B j
  dsimp only at model
  have twice := SlideOracleV2.twice_extra_le (projectedBlock B j) (W := C5.width B+C5.width (projectedBlock B j))
    (by omega)
  have jn := j.isLt
  have arith := round_arith (n := n) (d := n-j.val) (by omega) (Nat.sub_le ..) (width_cells B)
    (width_cells (lifted B j)) (width_cells (reduceSuffix (lifted B j) j.val)) hp ha hs
  have chosen : chosenChange B j=(C5.install (projectedBlock B j) (selectCoeff (projectedBlock B j)).out).out := rfl
  rw [chosen] at arith
  omega

/-- The arithmetic of the last pass. -/
theorem final_arith {n W wR wS : ℕ} (cR : 5*(n*n)+n+n+1 ≤ wR) (cS : 5*(n*n)+n+n+1 ≤ wS)
    (hW : W ≤ 2700*(wR+2)^3) :
    enterSteps+suffixFee n (Kern.coreSteps n W)+2 ≤ arithmeticFee (wR+wS) := by
  obtain ⟨Z,hZdef⟩ : ∃ Z, Z=wR+wS+2 := ⟨_,rfl⟩
  have fee : arithmeticFee (wR+wS)=64*Z^8 := by unfold arithmeticFee; rw [hZdef]
  rw [fee]
  by_cases n0 : n=0
  · subst n0
    rw [enterSteps_eq,finalFee_eq]
    have z4 : 4 ≤ Z := by omega
    have := Nat.pow_le_pow_left z4 8
    norm_num at this ⊢
    omega
  · have k := finalFee_le n W
    have hn : 1 ≤ n := Nat.pos_of_ne_zero n0
    have nn1 : 1 ≤ n*n := Nat.mul_le_mul hn hn
    have nsq := Nat.le_mul_self n
    have hZ : 10*(n*n)+4*n+4 ≤ Z := by omega
    have cubes : (n+1)^3 ≤ 8*n^3 := by
      have := Nat.pow_le_pow_left (show n+1 ≤ 2*n by omega) 3
      have e : (2*n)^3=8*n^3 := by ring
      omega
    have hund : 100*n^3 ≤ Z^2 := by
      have h1 : 10*n ≤ Z := by omega
      have h2 : 10*(n*n) ≤ Z := by omega
      calc 100*n^3 = (10*n)*(10*(n*n)) := by ring
        _ ≤ Z*Z := Nat.mul_le_mul h1 h2
        _ = Z^2 := by ring
    have zr : wR+2 ≤ Z := by omega
    have z3 : 1 ≤ Z^3 := Nat.one_le_pow _ _ (by omega)
    have v1 : W+1 ≤ 2701*Z^3 := by
      have := Nat.mul_le_mul_left 2700 (Nat.pow_le_pow_left zr 3)
      omega
    have z0 : 18 ≤ Z := by omega
    have big : 5832 ≤ Z^3 := by
      have := Nat.pow_le_pow_left z0 3
      norm_num at this ⊢; omega
    have r : 100*(1000*((n+1)^3*(W+1))) ≤ 100*(64*Z^8) := by
      calc 100*(1000*((n+1)^3*(W+1))) = 1000*((100*(n+1)^3)*(W+1)) := by ring
        _ ≤ 1000*((8*Z^2)*(2701*Z^3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) v1)
        _ = 21608000*(Z^2*Z^3) := by ring
        _ ≤ 6400*(Z^3*(Z^2*Z^3)) := by
          have := Nat.mul_le_mul_right (Z^2*Z^3) big
          omega
        _ = 100*(64*Z^8) := by ring
    have r' := Nat.le_of_mul_le_mul_left r (by decide)
    omega

/-- **Final settlement** with the last core at its own data width. -/
theorem final_settled3 {n} (A : RationalBasis n) (W : ℕ)
    (hW : W ≤ 2700*(C5.width (rounds A n).out+2)^3) :
    enterSteps+suffixFee n (Kern.coreSteps n W)+2 ≤
      arithmeticFee (C5.width (rounds A n).out+C5.width (reduceSuffix (rounds A n).out 0)) :=
  final_arith (width_cells _) (width_cells _) hW

/-! ### Kernels at cwork's widths -/

theorem embedAtWindow {a : Input} {A : RationalBasis a.n} {w : Window} (sz : sized w a 2 (wordsB A)) (j : Fin a.n)
    {c : ColumnLayout a.n (a.n-j.val)} (hc : c=columnLayout w a.n (a.n-j.val) (Nat.sub_le ..))
    (wU : ∀ k l, bits (chosenChange (rounds A j.val).out j k l) ≤ (w.env 0).width)
    (wE : ∀ k l, bits (C5.embed (d := a.n) j.val (chosenChange (rounds A j.val).out j) k l) ≤ (w.env 0).width) :
    PRule w embedChange (SlideDescriptors.bank ∪ Finset.Ico c.embed (c.embed+2*(a.n*a.n)))
      [reg 3 c.fp,field c.fp 0 a.n,field c.fp 1 a.n,field c.fp 29 (SlidePort.outputBase c.work a.n (a.n-j.val)),
        field c.fp 6 j.val,field c.fp 18 (a.n-j.val),field c.fp 22 c.embed,
        change (SlidePort.outputBase c.work a.n (a.n-j.val)) (chosenChange (rounds A j.val).out j)]
      [change c.embed (C5.embed (d := a.n) j.val (chosenChange (rounds A j.val).out j))]
      (Kern.embedSteps a.n) := by
  obtain ⟨e1,e2,e3,e4⟩ := rootRoom sz
  generalize page a.n a.S = P at e3 e4
  have hi := w.above
  have cw : c.work=workBase (frameBase w a.n) a.n := by subst hc; rfl
  have cf : c.fp=frameBase w a.n := by subst hc; rfl
  have pHi := c.above; have pEnd := c.packetEnd; have fEnd := c.frameEnd
  have mEnd := c.projectEnd; have rEnd := c.recordEnd; have zEnd := c.coeffEnd
  have eEnd := c.embedEnd; have cEnd := c.matrixEnd
  have rr : (a.n-j.val)*(a.n-j.val) ≤ a.n*a.n := Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..)
  have nr : a.n*(a.n-j.val) ≤ a.n*a.n := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have jn := j.isLt
  have ob : SlidePort.outputBase c.work a.n (a.n-j.val)=
      c.work+96+2*(a.n*(a.n-j.val))+2*((a.n-j.val)*(a.n-j.val))+(a.n-j.val) := by
    unfold SlidePort.outputBase SlidePort.coeffBase SlidePort.changeBase SlidePort.basisBase SlideCalls.frameWords
    rfl
  exact Kern.embedP w (chosenChange (rounds A j.val).out j) c.fp (SlidePort.outputBase c.work a.n (a.n-j.val))
    c.embed j.val (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) wU wE

/-- **apply** at `max (width B) (width U)` with cwork's bounds. -/
theorem applyAtWindow {a : Input} {A : RationalBasis a.n} {w : Window} (reach : ReachableRequest a A)
    (sz : sized w a 2 (wordsB A)) (j : Fin a.n)
    {c : ColumnLayout a.n (a.n-j.val)} (hc : c=columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)) :
    PRule w (SlideMatrices.applyChange 0 1 2 22 23) (SlideMemory.applyArea c.multiply)
      (SlideMemory.applyInputs c.multiply 0 1 2 22 23 (rounds A j.val).out
        (C5.embed (d := a.n) j.val (chosenChange (rounds A j.val).out j)))
      [SlideMemory.basis c.multiply.out (lifted (rounds A j.val).out j)]
      (applyFee a.n (max (C5.width (rounds A j.val).out) (C5.width (intMatrixRat (chosenChange (rounds A j.val).out j))))) := by
  obtain ⟨e1,e2,e3,e4⟩ := rootRoom sz
  generalize page a.n a.S = P at e3 e4
  have hi := w.above
  have cw : c.work=workBase (frameBase w a.n) a.n := by subst hc; rfl
  have ll := lllLimit c.work a.n
  have mp : c.multiply.p=c.work := rfl
  have jn := j.isLt
  have hx := C5.Widths.two a
  have high : max (C5.width (rounds A j.val).out) (C5.width (intMatrixRat (chosenChange (rounds A j.val).out j))) ≤
      (C5.Widths.scale a)^522 :=
    max_le (C5.Widths.raise hx (C5.Widths.round_power reach _ j.isLt.le) (by decide)) (C5.Widths.installed_power reach j).2
  have wd := stdBelow sz (C5.Widths.std high (by decide))
  have hD := stdBelow sz (C5.Widths.std (C5.Widths.dot_power hx (C5.Widths.dimension a) high) (by decide))
  have one : 1 ≤ max (C5.width (rounds A j.val).out) (C5.width (intMatrixRat (chosenChange (rounds A j.val).out j))) :=
    (show 1 ≤ C5.width (rounds A j.val).out by unfold C5.width; omega).trans (le_max_left ..)
  have wE := embed_bits (n := a.n) j.val (chosenChange (rounds A j.val).out j)
    (fun k l => C5.Widths.int_entry_word _ (le_max_right ..) k l) one
  have wA : ∀ r k, Rational.Width (applyChange (rounds A j.val).out
      (C5.embed (d := a.n) j.val (chosenChange (rounds A j.val).out j)) r k) (w.env 0).width := fun r k =>
    Kern.width_mono (C5.Widths.entry_of_width _ (C5.Widths.apply_width_std reach j) r k) (stdBelow sz le_rfl)
  exact Kern.applyFramePublic w c.multiply 2 22 23 (by decide) (by decide) (by decide) _ _ _ (by omega)
    (C5.Widths.entry_of_width _ (le_max_left ..)) (fun k l => intWidth (wE k l) one) wd hD wA
    (by rw [mp]; omega) (by omega) (by omega)

/-! ### The row from the selection and install pieces alone -/

theorem cores3_of_selects (s : SlideOracleV2.Interface (@exactMV)) (small : SmallQueries s) (large : LargeSelects s)
    (install : InstallRules) : CoresV3 s := by
  intro a w A hc sz
  have reach := SlideTopV2.reachable hc
  obtain ⟨fwd,fS⟩ := C5.Widths.final_operands_window reach sz
  refine ⟨fun j => ?_,Kern.coreSteps a.n (SlideSizeBounds.dataWidth (rounds A a.n).out),finalAt sz fwd fS,
    final_settled3 A _ (dataWidth_le _)⟩
  obtain ⟨iFee,ins,iPaid⟩ := install a w A reach sz j
  obtain ⟨e1,e2,e3,e4⟩ := rootRoom sz
  generalize page a.n a.S = P at e3 e4
  have hi := w.above
  have jn := j.isLt
  have dn : a.n*(a.n-j.val) ≤ a.n*a.n := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have wide := C5.Widths.projected_words_window reach sz j
  have sel : ∃ f1, PRule w (if a.n-j.val<64 then directQuery (SlideQueryV2.code s) else
        shortCall (MV.ChildText.short s.code))
      (selectArea (frameBase w a.n) (workBase (frameBase w a.n) a.n) (recordBase (frameBase w a.n) a.n)
        (coeffBase (frameBase w a.n) a.n) (a.n-j.val) w.hi)
      (selectInputs (roundBlock A j) (frameBase w a.n) (workBase (frameBase w a.n) a.n)
        (projectBase (frameBase w a.n)) (recordBase (frameBase w a.n) a.n) (coeffBase (frameBase w a.n) a.n))
      [reg 3 (frameBase w a.n),
        SlideMemory.coeff (coeffBase (frameBase w a.n) a.n) (selectCoeff (roundBlock A j)).out] f1 ∧
      f1+iFee ≤ (selectCoeff (roundBlock A j)).work+(C5.install (roundBlock A j) (selectCoeff (roundBlock A j)).out).work+
        2*SlideOracleV2.extra (roundBlock A j) := by
    by_cases lt : a.n-j.val<64
    · obtain ⟨QA,qFee,QAin,q1,q257,query,qPaid⟩ := small a w A reach sz j lt
      refine ⟨_,smallBranch_of_query w (rounds A j.val).out j (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..))
        (SlideQueryV2.code s) (MV.ChildText.short s.code) QA w.hi qFee lt ?_ (by omega) q1 q257 QAin ?_ query wide,
        child_small _ _ _ qFee iFee qPaid iPaid⟩
      · show workBase (frameBase w a.n) a.n+2*(a.n*(a.n-j.val))<w.hi; omega
      · show workBase (frameBase w a.n) a.n+2*(a.n*(a.n-j.val)) ≤ w.hi; omega
    · obtain ⟨sFee,rule,sPaid⟩ := large a w A reach sz j (by omega)
      refine ⟨sFee,?_,child_large _ _ _ sFee iFee sPaid iPaid⟩
      simp only [lt,↓reduceIte]; exact rule
  obtain ⟨f1,branch,paid⟩ := sel
  have G := SlideGramSize.gramOperands (rounds A j.val).out (C5.Widths.round_rank reach j.val j.isLt.le)
  have wdp : Kern.Widths a.n (SlideGramSize.gramWidth (rounds A j.val).out) (w.env 0).width :=
    widths_window sz (widths_down (C5.Widths.project_operands_std reach j).1 (le_max_left ..) (gramWidth_pos _))
  obtain ⟨swd,sS⟩ := C5.Widths.suffix_operands_window reach sz j
  obtain ⟨eU,eE⟩ := C5.Widths.embed_operands_window reach sz j
  refine ⟨w.hi,w.hi,![projectFee a.n (a.n-j.val) (SlideGramSize.gramWidth (rounds A j.val).out),f1,iFee,
      Kern.embedSteps a.n,
      applyFee a.n (max (C5.width (rounds A j.val).out) (C5.width (intMatrixRat (chosenChange (rounds A j.val).out j)))),
      Kern.coreSteps a.n (SlideSizeBounds.dataWidth (lifted (rounds A j.val).out j))],
    ⟨projectAt sz j rfl wdp G,branch,ins,embedAtWindow sz j rfl eU eE,applyAtWindow reach sz j rfl⟩,
    suffixAt sz j swd sS,C5.Widths.lifted_words_window reach sz j,le_rfl,le_rfl,?_⟩
  have k := round_settled3 (rounds A j.val).out j (SlideGramSize.gramWidth (rounds A j.val).out)
    (max (C5.width (rounds A j.val).out) (C5.width (intMatrixRat (chosenChange (rounds A j.val).out j))))
    (SlideSizeBounds.dataWidth (lifted (rounds A j.val).out j)) f1 iFee le_rfl
    (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)) (dataWidth_le _) paid
  have e : roundFee (fun k => if k=5 then suffixFee a.n
      (![projectFee a.n (a.n-j.val) (SlideGramSize.gramWidth (rounds A j.val).out),f1,iFee,Kern.embedSteps a.n,
        applyFee a.n (max (C5.width (rounds A j.val).out) (C5.width (intMatrixRat (chosenChange (rounds A j.val).out j)))),
        Kern.coreSteps a.n (SlideSizeBounds.dataWidth (lifted (rounds A j.val).out j))] 5) else
      if k=1 then 3+(2+((1+![projectFee a.n (a.n-j.val) (SlideGramSize.gramWidth (rounds A j.val).out),f1,iFee,
        Kern.embedSteps a.n,
        applyFee a.n (max (C5.width (rounds A j.val).out) (C5.width (intMatrixRat (chosenChange (rounds A j.val).out j)))),
        Kern.coreSteps a.n (SlideSizeBounds.dataWidth (lifted (rounds A j.val).out j))] 1+2)+0)) else
      ![projectFee a.n (a.n-j.val) (SlideGramSize.gramWidth (rounds A j.val).out),f1,iFee,Kern.embedSteps a.n,
        applyFee a.n (max (C5.width (rounds A j.val).out) (C5.width (intMatrixRat (chosenChange (rounds A j.val).out j)))),
        Kern.coreSteps a.n (SlideSizeBounds.dataWidth (lifted (rounds A j.val).out j))] k) =
      14+(projectFee a.n (a.n-j.val) (SlideGramSize.gramWidth (rounds A j.val).out)+((3+(2+((1+f1+2)+0)))+(iFee+
        (Kern.embedSteps a.n+(applyFee a.n (max (C5.width (rounds A j.val).out)
          (C5.width (intMatrixRat (chosenChange (rounds A j.val).out j))))+
        (suffixFee a.n (Kern.coreSteps a.n (SlideSizeBounds.dataWidth (lifted (rounds A j.val).out j)))+
          (8+(14+(3+0))))))))) := rfl
  rw [e]
  omega

/-- The small branch from the provider placement and the fixed wrapper, with
the projected words from cwork. -/
theorem smallQueries_of_window (s : SlideOracleV2.Interface (@exactMV)) (place : SlideTopV2.DirectPlacements s)
    (wrap : QueryWrapper) : SmallQueries s :=
  smallQueries_of_parts s place wrap (fun _ _ _ reach sz j => C5.Widths.projected_words_window reach sz j)

/-! ### Hypotheses of the C5 row -/

/-- **Hypotheses of the C5 row**, supplied by `c5Remaining_of_parts` (all widths are discharged):
- `direct` (rb): the exact provider's relative placement for d<64;
- `short` (cslide, on rb's provider): the canonical short child's relative placement for d≥64;
- `wrapper` (fixed code: copy, charge, record of `SlideQueryV2.code`): `QueryWrapper`;
- `frame` (fixed code: the `shortCall` frame, cslide): `ShortFrame`;
- `install` (cslide): `InstallRules`. -/
structure C5Remaining (s : SlideOracleV2.Interface (@exactMV)) : Prop where
  direct : SlideTopV2.DirectPlacements s
  short : SlideTopV2.ShortPlacements s
  wrapper : QueryWrapper
  frame : ShortFrame
  install : InstallRules

theorem cores3_of_remaining (s : SlideOracleV2.Interface (@exactMV)) (h : C5Remaining s) : CoresV3 s :=
  cores3_of_selects s (smallQueries_of_window s h.direct h.wrapper) (largeSelects_of_parts s h.short h.frame)
    h.install

/-- **The C5 row from `C5Remaining`.** -/
theorem concrete_of_remaining (s : SlideOracleV2.Interface (@exactMV)) (eqCode : s.code=exactText)
    (h : C5Remaining s) : ∃ row : SlotCert concreteImage .reduceBasis, AtSelected concreteImage .reduceBasis row :=
  concreteV2_of_cores3 s eqCode (cores3_of_remaining s h)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
