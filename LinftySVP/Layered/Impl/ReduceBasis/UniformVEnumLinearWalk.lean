import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumLinearWords
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInWalk

/-! CVPP walk and scaling iterations in the dimension-separated operand window. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open UniformPrepared (FragmentIn)
open private UniformVEnumIn.borrow_room from LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInWalk
open private UniformVEnum.saveU from LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumWalk
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

theorem walkPrepareW₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (z : Coeff d)
    (p s tp vp zp xp n T X E : ℕ) (lay : Walk.Arrangement B V p s tp vp zp xp)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T) (xpT : xp + 2 * m ≤ T)
    (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (wb : width B ≤ E) (wt : pwidth t ≤ E) (wz : zwidth z ≤ E)
    (wx : pwidth (t + position B z) ≤ E) (polyX : arithmeticWords₂ m d E ≤ X) :
    FragW (seqs Walk.beforeFace) (Walk.residualWrites m xp)
      (fun a => Walk.Frame B t V p s tp vp zp xp n a ∧ CoeffAt a zp z)
      (fun b => Face.Input B (t + position B z) V p s xp vp b ∧ CoeffAt b zp z) T X := by
  have hi := lay.above
  have sep := lay.residual
  have hd : d ≤ E := (d_le_width B).trans wb
  have pb := enumArithmetic_bounds (m := m) (d := d) (E := E) le_rfl
  have bounds : Below B p s tp zp xp :=
    ⟨by omega, fun i j => (lay.basis i j).trans_le (by omega), by have := lay.point; omega, sep⟩
  let D := Walk.residualWrites m xp
  let x := t + position B z
  let P0 (a : Memory) := Walk.Frame B t V p s tp vp zp xp n a ∧ CoeffAt a zp z
  let P1 (a : Memory) := Walk.Frame B t V p s tp vp zp xp n a ∧ PointAt a xp x
  let P2 (a : Memory) := Literals a ∧ a rows.val = (m : ℤ) ∧ a target.val = (xp : ℤ) ∧ PointAt a xp x
  have s1 : FragW (residualTo MV.residual Walk.originalT current) D P0 P1 T X := by
    have area : residualRegs ∪ words xp (2 * m) ⊆ Walk.iterationWrites m d zp xp :=
      Finset.union_subset_union (by decide : residualRegs ⊆ Walk.iterationRegs) Finset.subset_union_right
    have sub : residualRegs ∪ words xp (2 * m) ⊆ D :=
      Finset.union_subset_union (by decide : residualRegs ⊆ residualRegs ∪ {153, 165}) (by rfl)
    apply ((residualW B t z p s tp zp xp T X E bounds cap mT dT xpT addrW sW wb wt wz
      (pb.2.1.trans polyX) (pb.2.2.2.1.trans polyX)).weaken (P' := P0)
      (fun a h => ⟨⟨h.1.matrix, h.1.point, h.2, h.1.homeT, h.1.currentPtr, h.1.literals⟩, h.1.outPtr⟩)
      (fun _ => id)).retain sub
    intro a b h fr pt
    exact ⟨h.1.keep (fr.mono area), pt⟩
  have s2 : FragW (op (mov target MV.residual)) D P1 P2 T X := by
    have wxp : bits (xp : ℤ) ≤ X := (Nat.size_le_size (by omega : xp ≤ T)).trans addrW
    have sub : ({165} : Finset ℕ) ⊆ D :=
      (by decide : ({165} : Finset ℕ) ⊆ residualRegs ∪ {153, 165}).trans Finset.subset_union_left
    apply ((movW target MV.residual xp T X cap wxp).weaken (P' := P1)
      (fun _ h => ⟨h.1.outPtr, h.1.literals.1⟩) (fun _ => id)).retain sub
    intro b c h fr ptr
    have hc := h.1.keep (fr.mono ((by decide : ({165} : Finset ℕ) ⊆ Walk.iterationRegs).trans Finset.subset_union_left))
    exact ⟨hc.literals, hc.matrix.height, ptr, h.2.keep (by decide : 256 ≤ 257) (fr.mono (by decide))⟩
  have s3 : FragW (pointWidth target MV.wt) D P2 (fun _ => True) T X := by
    have wX : max 2 (pwidth x) ≤ X := max_le (by have := pb.2.2.2.2; omega) (wx.trans (by have := pb.2.2.2.2; omega))
    have sub : insert MV.wt.val (locals 67) ⊆ D :=
      (by decide : insert MV.wt.val (locals 67) ⊆ residualRegs ∪ {153, 165}).trans Finset.subset_union_left
    exact (pointWidthW x target MV.wt xp T X (by decide) (by decide) (by decide) (by decide) cap mT
      (Or.inr ⟨by omega, xpT⟩) addrW wX).retain sub (fun _ _ _ _ _ => trivial)
  exact (s1.seq (s2.seq (s3.seq (FragW.skip D _ T X)))).withFragment
    (UniformVEnum.walkPrepareU B t V z p s tp vp zp xp n lay)

theorem walkFaceW₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (z : Coeff d)
    (p s tp vp zp xp n ops pk T X E : ℕ) (lay : Walk.Arrangement B V p s tp vp zp xp)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T) (xpT : xp + 2 * m ≤ T)
    (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (wb : width B ≤ E) (wt : pwidth t ≤ E) (wz : zwidth z ≤ E) (wv : ∀ v ∈ V, zwidth v ≤ E)
    (wx : pwidth (t + position B z) ≤ E) (polyX : arithmeticWords₂ m d E ≤ X)
    (opsW : (ops + (C5.face B (t + position B z) V).localOps).size ≤ X)
    (pkW : (max pk (C5.face B (t + position B z) V).peak).size ≤ X) :
    let x := t + position B z
    let r := C5.face B x V
    FragW (seqs Walk.faceParts) (Walk.faceWrites m xp)
      (fun a => Walk.Frame B t V p s tp vp zp xp n a ∧ CoeffAt a zp z ∧ MV.Ledger a ops pk)
      (fun e => Face.Input B x V p s xp vp e ∧ CoeffAt e zp z ∧ Face.Selected r.out e ∧
        Face.Borrow vp d V.length e ∧ MV.Ledger e (ops + r.localOps) (max pk r.peak)) T X := by
  intro x r
  have hi := lay.above
  have sep := lay.residual
  have hd : d ≤ E := (d_le_width B).trans wb
  have pb := enumArithmetic_bounds (m := m) (d := d) (E := E) le_rfl
  let D := Walk.faceWrites m xp
  let P0 (a : Memory) := Walk.Frame B t V p s tp vp zp xp n a ∧ CoeffAt a zp z ∧ MV.Ledger a ops pk
  let P1 (b : Memory) := Face.Input B x V p s xp vp b ∧ MV.Ledger b ops pk
  have s1 : FragW (seqs Walk.beforeFace) D P0 P1 T X := by
    have sub : Walk.residualWrites m xp ⊆ D := Finset.union_subset_union Finset.subset_union_left (by rfl)
    apply ((walkPrepareW₂ B t V z p s tp vp zp xp n T X E lay cap mT dT xpT addrW sW wb wt wz wx polyX).weaken
      (P' := P0) (fun _ h => ⟨h.1, h.2.1⟩) (fun _ => id)).retain sub
    intro a b h fr out
    have cash := h.2.2.keep fr
      (Finset.notMem_union.mpr ⟨by decide, by simp [words]; omega⟩)
      (Finset.notMem_union.mpr ⟨by decide, by simp [words]; omega⟩)
    exact ⟨out.1, cash⟩
  have cwW : ∀ v ∈ V, UniformPrepared.coeffWords v ≤ X := fun v hv => by
    have pv := enumArithmetic_bounds (m := m) (d := d) (E := E) (wv v hv)
    exact pv.2.2.2.2.trans polyX
  have w7 : 7 ≤ X := by
    have h4 := small_le_arithmeticWords₂ m d E
    omega
  have s2 : FragW Face.body D P1 (fun _ => True) T X := by
    have sub : Face.writes ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
    exact (faceW B x V p s xp vp ops pk T X E cap mT dT
      (fun row col => by have := lay.basis row col; omega) (Or.inr xpT)
      (by have := lay.facets; omega) addrW sW wb wx wv (pb.2.1.trans polyX) (pb.2.2.1.trans polyX)
      (pb.1.trans polyX) cwW w7 opsW pkW).retain sub (fun _ _ _ _ _ => trivial)
  have full : FragW (seqs Walk.faceParts) D P0 (fun _ => True) T X :=
    FragW.append (xs := Walk.beforeFace) (ys := [Face.body]) s1 (s2.seq (FragW.skip D _ T X))
  exact full.withFragment (UniformVEnum.walkFaceU B t V z p s tp vp zp xp n ops pk lay)

/-! ### `Walk.billParts` -/

theorem walkBillW₂ {m d} (B : Mat m d) (t x : Point m) (V : List (Coeff d)) (z : Coeff d) (best : ℚ × Coeff d)
    (p s tp vp zp xp n ops pk T X E : ℕ) (lay : Walk.Arrangement B V p s tp vp zp xp)
    (cap : 257 ≤ T) (zpT : zp + d ≤ T) (addrW : T.size ≤ X)
    (wb : width B ≤ E) (wx : pwidth x ≤ E) (wz : zwidth z ≤ E) (wv : zwidth best.2 ≤ E)
    (nE : n.size ≤ E) (polyX : arithmeticWords₂ m d E ≤ X)
    (opsW : (ops + arithmeticFee (Walk.arg B x n z best.2)).size ≤ X)
    (pkW : (max pk (Walk.arg B x n z best.2)).size ≤ X) :
    FragW (seqs Walk.billParts) Walk.chargeWrites (UniformVEnum.WalkBill B t x V z best p s tp vp zp xp n ops pk)
      (fun b => Rational.Pair b 142 (n : ℚ) ∧ MV.Ledger b (ops + arithmeticFee (Walk.arg B x n z best.2))
        (max pk (Walk.arg B x n z best.2))) T X := by
  let P := UniformVEnum.WalkBill B t x V z best p s tp vp zp xp n ops pk
  let arg := Walk.arg B x n z best.2
  have hd : d ≤ E := (d_le_width B).trans wb
  have cwZ : UniformPrepared.coeffWords z ≤ X := (enumArithmetic_bounds (m := m) (d := d) (E := E) wz).2.2.2.2.trans polyX
  have cwV : UniformPrepared.coeffWords best.2 ≤ X := (enumArithmetic_bounds (m := m) (d := d) (E := E) wv).2.2.2.2.trans polyX
  have h4 := small_le_arithmeticWords₂ m d E
  have twoX : 2 ≤ X := by omega
  have nW : bits (n : ℤ) ≤ X := nE.trans (by omega)
  have argW : arg.size ≤ X := (Nat.size_le_size (le_max_right ..)).trans pkW
  have r : RunsW (seqs Walk.billParts) P T X := by
    intro w hT hX a ha
    obtain ⟨sp, spAddr, spVec⟩ := ha.selected.vector
    have spRoom : sp = 0 ∨ sp + d ≤ T := UniformVEnumIn.borrow_room ha.borrow spAddr lay.facets (by omega)
    obtain ⟨b, k1, st1, _, ab, xw⟩ := UniformPrepared.coeffWidthIn current 140 zp T X z (by decide) (by decide)
      (by decide) (by decide) cap (Or.inr zpT) addrW cwZ w ⟨hT, hX⟩ a
      ⟨ha.frame.literals, ha.frame.matrix.columns, ha.frame.currentPtr, ha.current⟩
    have abLow := ab.mono (by decide : insert 140 (locals 67) ⊆ locals 141)
    have litB := local_literals abLow ha.frame.literals
    obtain ⟨c, k2, st2, _, bc, yw⟩ := UniformPrepared.coeffWidthIn Face.winner 141 sp T X best.2 (by decide) (by decide)
      (by decide) (by decide) cap spRoom addrW cwV w ⟨hT, hX⟩ b
      ⟨litB, (ab _ (by decide)).trans ha.frame.matrix.columns, (ab _ (by decide)).trans spAddr,
        spVec.keep (by decide : 141 ≤ 257) abLow⟩
    let F : Finset ℕ := locals 67 ∪ {140, 141}
    have ac : SameOutside F a c := (ab.mono (by decide)).trans (bc.mono (by decide))
    have litC := local_literals (ac.mono (by decide : F ⊆ locals 142)) ha.frame.literals
    obtain ⟨e, k3, st3, _, ce, len⟩ := UniformPrepared.bitLengthIn Walk.scale 142 (n : ℤ) w
      ⟨cap.trans hT, (max_le twoX nW).trans hX⟩ c ⟨litC, (ac _ (by decide)).trans ha.frame.scaleVal⟩
    let G : Finset ℕ := locals 67 ∪ {140, 141, 142}
    have ae : SameOutside G a e := (ac.mono (by decide)).trans (ce.mono (by decide))
    have e153 : e 153 = (pwidth x : ℤ) := (ae 153 (by decide)).trans ha.width
    have e140 : e 140 = (zwidth z : ℤ) := (ce 140 (by decide)).trans ((bc 140 (by decide)).trans xw)
    have e141 : e 141 = (zwidth best.2 : ℤ) := (ce 141 (by decide)).trans yw
    have e142 : e 142 = (n.size : ℤ) := by simpa [addressBits, bits, FasterSVP.RAM.bits] using len
    obtain ⟨f, _, st4, ef, sum⟩ := widthArgW (width B) (pwidth x)
      [(140, zwidth z), (141, zwidth best.2), (142, n.size)] T X cap
      (by simpa [arg, Walk.arg, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using argW)
      (by simp [List.forall_mem_cons, List.forall_mem_singleton, widthArg]) w hT hX e
      ⟨(ae 152 (by decide)).trans ha.frame.widthB, e153, by simpa [List.forall_mem_cons] using
        (And.intro e140 (And.intro e141 e142))⟩
    have fArg : f widthArg.val = (arg : ℤ) := by
      simpa [arg, Walk.arg, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using sum
    let H : Finset ℕ := G ∪ {154}
    have af : SameOutside H a f := (ae.mono Finset.subset_union_left).trans (ef.mono Finset.subset_union_right)
    obtain ⟨g, k5, st5, fg, _⟩ := cvpChargeW arg ops pk T X cap (by omega) opsW pkW w hT hX f
      ⟨fArg, ha.bill.keep af (by decide) (by decide), local_literals (af.mono (by decide : H ⊆ locals 155)) ha.frame.literals⟩
    have ag : SameOutside Walk.chargeWrites a g := (af.mono (by decide)).trans (fg.mono (by decide))
    let mvOps : Ops := [mov 142 Walk.scale, .const 143 1]
    have mvSafe : safeBlock w mvOps g := by
      have hi' := cap.trans hT
      have g174 : g 174 = (n : ℤ) := (ag 174 (by decide)).trans ha.frame.scaleVal
      have g44 : g 44 = 0 := (ag 44 (by decide)).trans ha.frame.literals.1
      have w1 : bits (1 : ℤ) ≤ (w.env 0).width := (by decide : bits (1 : ℤ) = 1) ▸ ((by omega : 1 ≤ X).trans hX)
      simp [mvOps, mov, zero, Walk.scale, safeBlock, safeOp, Named.Op.lower, bank, Op.eval, Op.instruction,
        memoryAddresses, operands, Finsupp.update_apply, g174, g44, show addressBits n ≤ _ from nW.trans hX,
        show bits (0 : ℤ) ≤ _ from Nat.zero_le _, w1]
      all_goals omega
    exact ⟨_, _, st1.seq (st2.seq (st3.seq (st4.seq (st5.seq ((Steps.block mvOps mvSafe).seq (Steps.skip _ _))))))⟩
  exact r.withFragment (UniformVEnum.walkBillU B t x V z best p s tp vp zp xp n ops pk)

/-! ### `Walk.again`, `Walk.iteration`, `whilePos`, and `Walk.body` -/

theorem walkAgainRuns₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp xp n : ℕ)
    (z : Coeff d) (best : ℚ × Coeff d) (k ops pk T X E : ℕ) (lay : Walk.Arrangement B V p s tp vp zp xp)
    (cap : 257 ≤ T) (zpT : zp + d ≤ T) (addrW : T.size ≤ X)
    (wz : zwidth z ≤ E) (wv : zwidth best.2 ≤ E) (nE : n.size ≤ E)
    (polyX : arithmeticWords₂ m d E ≤ X)
    (remW : (k + 1).size ≤ X) (opsW : (ops + Walk.lastFee k).size ≤ X) :
    RunsW Walk.again (UniformVEnum.WalkChoice B t V p s tp vp zp xp n z best (k + 1) ops pk) T X := by
  intro w hT hX a ha
  obtain ⟨sp, spAddr, spVec⟩ := ha.selected.vector
  have spRoom : sp = 0 ∨ sp + d ≤ T := UniformVEnumIn.borrow_room ha.borrow spAddr lay.facets (by omega)
  have sy : ReadableDuring sp zp d := ha.borrow.safe spAddr lay.facets
  have hi := lay.above
  have EX : 2 * E + 1 ≤ X := by
    have h4 := small_le_arithmeticWords₂ m d E
    omega
  have vW : ∀ i, bits (z i) ≤ X := fun i => ((C5.Widths.coeff_word z i).trans wz).trans (by omega)
  have zW : ∀ i, bits (best.2 i) ≤ X := fun i => ((C5.Widths.coeff_word best.2 i).trans wv).trans (by omega)
  have sW : n.size ≤ X := nE.trans (by omega)
  have prodW : ∀ i, bits (best.2 i * (n : ℤ)) ≤ X := fun i =>
    ((Random.bits_mul_le (best.2 i) (n : ℤ)).trans (Nat.add_le_add ((C5.Widths.coeff_word best.2 i).trans wv) nE)).trans (by omega)
  have resW : ∀ i, bits (z i - best.2 i * (n : ℤ)) ≤ X := fun i => by
    have h1 : bits (z i) ≤ 2 * E := ((C5.Widths.coeff_word z i).trans wz).trans (by omega)
    have h2 : bits (best.2 i * (n : ℤ)) ≤ 2 * E :=
      (Random.bits_mul_le (best.2 i) (n : ℤ)).trans ((Nat.add_le_add ((C5.Widths.coeff_word best.2 i).trans wv) nE).trans (by omega))
    exact (Random.bits_sub_le (z i) (best.2 i * (n : ℤ)) h1 h2).trans EX
  obtain ⟨b, k1, st1, ab, _⟩ := subScaledW current Face.winner Walk.scale zp sp T X z best.2 n hi
    (by decide) (by decide) (by decide) sy cap zpT spRoom addrW vW zW sW prodW resW w hT hX a
    ⟨ha.frame.currentPtr, ha.frame.currentPtr, spAddr, ha.frame.scaleVal, ha.frame.matrix.columns,
      ha.frame.literals, ha.vector, spVec⟩
  have reg (r : R) (hr : 120 ≤ r.val) := outside_cursor hi ab r hr
  have b45 : b 45 = 1 := (vector_literals hi ab ha.frame.literals).2.1
  have b216 : b 216 = (ops : ℤ) := (reg ledger (by decide)).trans ha.bill.1
  obtain ⟨c, _, rest, _⟩ := countFeeW Walk.remaining k ops T X cap (by decide) (by decide) remW opsW
    w hT hX b ⟨(reg Walk.remaining (by decide)).trans ha.left, b45, b216⟩
  exact ⟨c, _, st1.seq rest⟩

theorem walkIterationW₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp xp n : ℕ)
    (z : Coeff d) (k ops pk T X E : ℕ) (lay : Walk.Arrangement B V p s tp vp zp xp)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T) (xpT : xp + 2 * m ≤ T)
    (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (wb : width B ≤ E) (wt : pwidth t ≤ E) (wv : ∀ v ∈ V, zwidth v ≤ E)
    (pkE : (C5.walk B V t n (k + 1) z).peak ≤ E)
    (polyX : arithmeticWords₂ m d E ≤ X) (remW : (k + 1).size ≤ X)
    (opsW : (ops + (C5.walk B V t n (k + 1) z).localOps).size ≤ X)
    (pkW : (max pk (C5.walk B V t n (k + 1) z).peak).size ≤ X) :
    let r := Walk.choice B t V z
    let active := (n : ℚ) < r.out.1
    FragW Walk.iteration (Walk.iterationWrites m d zp xp)
      (UniformVEnum.WalkLive B t V p s tp vp zp xp n z (k + 1) ops pk)
      (UniformVEnum.WalkLive B t V p s tp vp zp xp n (if active then Walk.moved n z r.out.2 else z)
        (if active then k else 0) (ops + Walk.fee B t V n z + (if active then Walk.lastFee k else 0))
        (max pk (Walk.peakAt B t V n z))) T X := by
  intro r active
  let x := t + position B z
  let D := Walk.iterationWrites m d zp xp
  have hi := lay.above
  have sep := lay.residual
  have hd : d ≤ E := (d_le_width B).trans wb
  have pb := enumArithmetic_bounds (m := m) (d := d) (E := E) le_rfl
  have wf := walk_succ_facts B V t n k z
  have swE : Walk.stepWidth B t V n z ≤ E := wf.2.2.1.trans pkE
  have wx : pwidth x ≤ E := by dsimp only [x]; unfold Walk.stepWidth Walk.arg at swE; omega
  have nE : n.size ≤ E := by unfold Walk.stepWidth Walk.arg at swE; omega
  have wz : zwidth z ≤ E := by unfold Walk.stepWidth Walk.arg at swE; omega
  have wbest : zwidth r.out.2 ≤ E := by dsimp only [r]; unfold Walk.stepWidth Walk.arg at swE; omega
  have faceOpsW : (ops + r.localOps).size ≤ X :=
    (Nat.size_le_size (Nat.add_le_add_left wf.1 ops)).trans opsW
  have facePkW : (max pk r.peak).size ≤ X :=
    (Nat.size_le_size (max_le_max_left pk wf.2.1)).trans pkW
  have billOpsW : (ops + r.localOps + arithmeticFee (Walk.arg B x n z r.out.2)).size ≤ X :=
    (Nat.size_le_size (by dsimp only [x, r]; unfold Walk.fee Walk.stepWidth at wf; omega)).trans opsW
  have billPkW : (max (max pk r.peak) (Walk.arg B x n z r.out.2)).size ≤ X :=
    (Nat.size_le_size (by
      have : max (max pk r.peak) (Walk.arg B x n z r.out.2) = max pk (Walk.peakAt B t V n z) := by
        dsimp only [x, r]; unfold Walk.peakAt Walk.stepWidth; omega
      rw [this]; exact max_le_max_left pk (max_le wf.2.1 wf.2.2.1))).trans pkW
  let P0 := UniformVEnum.WalkLive B t V p s tp vp zp xp n z (k + 1) ops pk
  let P1 (b : Memory) := UniformVEnum.WalkBill B t x V z r.out p s tp vp zp xp n (ops + r.localOps) (max pk r.peak) b ∧
    b Walk.remaining.val = ((k + 1 : ℕ) : ℤ)
  let P2 := UniformVEnum.WalkChoice B t V p s tp vp zp xp n z r.out (k + 1)
    ((ops + r.localOps) + arithmeticFee (Walk.arg B x n z r.out.2))
    (max (max pk r.peak) (Walk.arg B x n z r.out.2))
  have area : Walk.faceWrites m xp ⊆ D := Finset.union_subset_union (by decide) Finset.subset_union_right
  have push {S : Finset ℕ} (inc : S ⊆ Walk.iterationRegs) : S ⊆ D := inc.trans Finset.subset_union_left
  have s1 : FragW (seqs Walk.faceParts) D P0 P1 T X := by
    apply ((walkFaceW₂ B t V z p s tp vp zp xp n ops pk T X E lay cap mT dT xpT addrW sW wb wt wz wv wx polyX
      faceOpsW facePkW).weaken (P' := P0) (fun _ h => ⟨h.frame, h.vector, h.bill⟩) (fun _ => id)).retain area
    intro a b h ab face
    have hb := h.frame.keep (ab.mono area)
    have brem : b Walk.remaining.val = ((k + 1 : ℕ) : ℤ) :=
      (ab _ (Finset.notMem_union.mpr ⟨by decide, by simp [words]; omega⟩)).trans h.left
    exact ⟨⟨hb, face.2.2.1, face.2.2.2.1, face.2.1, face.1.pointWidth, face.2.2.2.2⟩, brem⟩
  have s2 : FragW (seqs Walk.billParts) D P1 P2 T X := by
    apply ((walkBillW₂ B t x V z r.out p s tp vp zp xp n (ops + r.localOps) (max pk r.peak) T X E lay cap
      (by omega) addrW wb wx wz wbest nE polyX billOpsW billPkW).weaken (P' := P1) (fun _ h => h.1)
      (fun _ => id)).retain (push (by decide))
    intro b c h bc bill
    exact ⟨⟨h.1.frame.keep (bc.mono (push (by decide))),
      h.1.current.keep (by decide : 256 ≤ 257) (bc.mono (by decide)),
      (bc _ (by decide)).trans h.2, bill.2⟩,
      h.1.selected.keep bc (by decide) (by decide) (by decide) (by decide),
      h.1.borrow.keep bc (by decide), bill.1⟩
  have rW : Rational.Width r.out.1 (ratioValW m d E) := face_out_width B x V wb wx wv
  have nQ : Rational.Width (n : ℚ) (ratioValW m d E) := by
    refine ⟨?_, ?_⟩
    · change (n : ℤ).natAbs.size ≤ ratioValW m d E
      simp only [Int.natAbs_natCast]; unfold ratioValW; omega
    · simp only [Rat.den_natCast]
      change bits ((1 : ℕ) : ℤ) ≤ ratioValW m d E
      have : bits ((1 : ℕ) : ℤ) = 1 := rfl
      unfold ratioValW; omega
  have s3 : FragW Walk.testCode D P2 (fun _ => True) T X := by
    apply cvpQltW 142 Face.ratio (n : ℚ) r.out.1 (ratioValW m d E) T X
      (by decide) (by decide) (by decide) (by decide) cap nQ rW (pb.1.trans polyX)
      (push (by decide : ({47, 48, 49} : Finset ℕ) ⊆ Walk.iterationRegs))
      (Finset.mem_union_left _ (by decide : ctl ∈ Walk.iterationRegs))
      (fun _ h => h.scalePair) (fun _ h => h.selected.ratioVal)
      (fun a b h fr => ⟨⟨h.frame.keep (fr.mono (push (by decide))), h.vector.bank fr (by decide),
        (fr _ (by decide)).trans h.left, h.bill.keep fr (by decide) (by decide)⟩,
        h.selected.keep fr (by decide) (by decide) (by decide) (by decide),
        h.borrow.keep fr (by decide), keepPair fr (by decide) (by decide) h.scalePair⟩)
      (fun _ _ => trivial)
    · intro act
      have actOps : ((ops + r.localOps + arithmeticFee (Walk.arg B x n z r.out.2)) + Walk.lastFee k).size ≤ X :=
        (Nat.size_le_size (by have := (wf.2.2.2.2 act).2.2; dsimp only [x, r]; unfold Walk.fee Walk.stepWidth at this; omega)).trans opsW
      have rAgain := walkAgainRuns₂ B t V p s tp vp zp xp n z r.out k
        (ops + r.localOps + arithmeticFee (Walk.arg B x n z r.out.2))
        (max (max pk r.peak) (Walk.arg B x n z r.out.2)) T X E lay cap (by omega) addrW
        wz wbest nE polyX remW actOps
      exact (rAgain.withFragment (UniformVEnum.againRuns B t V p s tp vp zp xp n z r.out k
        (ops + r.localOps + arithmeticFee (Walk.arg B x n z r.out.2))
        (max (max pk r.peak) (Walk.arg B x n z r.out.2)) lay |>.withSpec
        (fun a h => by
          obtain ⟨u, ph, fr, _⟩ := Walk.again_path h.frame z r.out h.vector h.selected h.borrow k
            (ops + r.localOps + arithmeticFee (Walk.arg B x n z r.out.2))
            (max (max pk r.peak) (Walk.arg B x n z r.out.2)) h.left h.bill
          exact ⟨u, ph, fr, trivial⟩))).retain
        (Finset.union_subset_union (by decide : vecTemps ∪ {177, 216} ⊆ Walk.iterationRegs) Finset.subset_union_left)
        (fun _ _ _ _ _ => trivial)
    · intro _
      exact (FragW.ofIn (constIn Walk.remaining 0 T X cap (Nat.zero_le X) P2) le_rfl le_rfl).retain
        (push (by decide)) (fun _ _ _ _ _ => trivial)
  have full : FragW Walk.iteration D P0 (fun _ => True) T X :=
    FragW.append (xs := Walk.faceParts ++ Walk.billParts) (ys := [Walk.testCode])
      (FragW.append (xs := Walk.faceParts) (ys := Walk.billParts) s1 s2) (s3.seq (FragW.skip D _ T X))
  exact full.withFragment (UniformVEnum.walkIterationU B t V p s tp vp zp xp n z k ops pk lay)

theorem walkLoopW₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp xp n : ℕ)
    (k : ℕ) (z : Coeff d) (ops pk T X E : ℕ) (lay : Walk.Arrangement B V p s tp vp zp xp)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T) (xpT : xp + 2 * m ≤ T)
    (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (wb : width B ≤ E) (wt : pwidth t ≤ E) (wv : ∀ v ∈ V, zwidth v ≤ E)
    (pkE : (C5.walk B V t n (k + 1) z).peak ≤ E)
    (polyX : arithmeticWords₂ m d E ≤ X) (remW : (k + 1).size ≤ X)
    (opsW : (ops + (C5.walk B V t n (k + 1) z).localOps).size ≤ X)
    (pkW : (max pk (C5.walk B V t n (k + 1) z).peak).size ≤ X) :
    FragW (.whilePos Walk.remaining Walk.iteration) (Walk.iterationWrites m d zp xp)
      (UniformVEnum.WalkLive B t V p s tp vp zp xp n z (k + 1) ops pk)
      (Walk.Frame B t V p s tp vp zp xp n) T X := by
  let D := Walk.iterationWrites m d zp xp
  have ctlD : ctl ∈ D := Finset.mem_union_left _ (by decide : ctl ∈ Walk.iterationRegs)
  induction k generalizing z ops pk with
  | zero =>
    have it := walkIterationW₂ B t V p s tp vp zp xp n z 0 ops pk T X E lay cap mT dT xpT addrW sW wb wt wv
      pkE polyX remW opsW pkW
    refine FragW.more (x := 1) cap remW (by decide) (fun _ h => h.left) ctlD (fun _ h => h.reset) it ?_
    exact FragW.done (x := 0) cap (Nat.zero_le X) (by decide) (fun _ h => by simpa using h.left) ctlD
      (fun a h => h.frame.keep ((SameOutside.refl D a).update ctlD 1))
  | succ j ih =>
    have it := walkIterationW₂ B t V p s tp vp zp xp n z (j + 1) ops pk T X E lay cap mT dT xpT addrW sW wb wt wv
      pkE polyX remW opsW pkW
    let r := Walk.choice B t V z
    let act := (n : ℚ) < r.out.1
    by_cases hact : act
    · have hact' : (n : ℚ) < (Walk.choice B t V z).out.1 := hact
      have wf := (walk_succ_facts B V t n (j + 1) z).2.2.2.2 hact'
      have lf0 : Walk.lastFee (j + 1) = 0 := rfl
      have hops_eq : Walk.fee B t V n z + (C5.walk B V t n (j + 1) (Walk.moved n z r.out.2)).localOps =
          (C5.walk B V t n (j + 2) z).localOps := wf.1
      have ih' := ih (Walk.moved n z r.out.2) (ops + Walk.fee B t V n z) (max pk (Walk.peakAt B t V n z))
        (wf.2.1.trans pkE) ((Nat.size_le_size (by omega : j + 1 ≤ j + 2)).trans remW)
        (by rw [Nat.add_assoc, hops_eq]; exact opsW)
        (by
          have h1 : (C5.walk B V t n (j + 2) z).peak = max (Walk.peakAt B t V n z) (C5.walk B V t n (j + 1) (Walk.moved n z r.out.2)).peak := by
            have hm := Walk.model_step B V t n (j + 1) z
            have hpk := congrArg C5.Run.peak hm
            simpa [Walk.tailRun, r, hact'] using hpk
          rw [max_assoc, ← h1]; exact pkW)
      have it' : FragW Walk.iteration D (UniformVEnum.WalkLive B t V p s tp vp zp xp n z (j + 2) ops pk)
          (UniformVEnum.WalkLive B t V p s tp vp zp xp n (Walk.moved n z r.out.2) (j + 1)
            (ops + Walk.fee B t V n z) (max pk (Walk.peakAt B t V n z))) T X := by
        simpa [r, hact', lf0] using it
      exact FragW.more (x := ((j + 2 : ℕ) : ℤ)) cap remW (by positivity) (fun _ h => h.left) ctlD
        (fun _ h => h.reset) it' ih'
    · have hact' : ¬(n : ℚ) < (Walk.choice B t V z).out.1 := hact
      have it' : FragW Walk.iteration D (UniformVEnum.WalkLive B t V p s tp vp zp xp n z (j + 2) ops pk)
          (UniformVEnum.WalkLive B t V p s tp vp zp xp n z 0 (ops + Walk.fee B t V n z)
            (max pk (Walk.peakAt B t V n z))) T X := by
        simpa [r, hact'] using it
      refine FragW.more (x := ((j + 2 : ℕ) : ℤ)) cap remW (by positivity) (fun _ h => h.left) ctlD
        (fun _ h => h.reset) it' ?_
      exact FragW.done (x := 0) cap (Nat.zero_le X) (by decide) (fun _ h => h.left) ctlD
        (fun a h => h.frame.keep ((SameOutside.refl D a).update ctlD 1))

theorem walkW₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d))
    (p s tp vp zp xp n fuel : ℕ) (z : Coeff d) (ops pk T X E : ℕ)
    (lay : Walk.Arrangement B V p s tp vp zp xp)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T) (xpT : xp + 2 * m ≤ T)
    (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (wb : width B ≤ E) (wt : pwidth t ≤ E) (wv : ∀ v ∈ V, zwidth v ≤ E)
    (pkE : (C5.walk B V t n fuel z).peak ≤ E)
    (polyX : arithmeticWords₂ m d E ≤ X) (fuelW : fuel.size ≤ X)
    (opsW : (ops + (C5.walk B V t n fuel z).localOps).size ≤ X)
    (pkW : (max pk (C5.walk B V t n fuel z).peak).size ≤ X) :
    let r := C5.walk B V t n fuel z
    FragW Walk.body (Walk.bodyWrites m d zp xp)
      (UniformVEnum.WalkInput B t V p s tp vp zp xp n fuel z ops pk)
      (fun u => CoeffAt u zp r.out ∧ MV.Ledger u (ops + r.localOps) (max pk r.peak) ∧ Face.Input B t V p s tp vp u) T X := by
  intro r
  let D := Walk.bodyWrites m d zp xp
  let DI := Walk.iterationWrites m d zp xp
  have subI : DI ⊆ D := Finset.union_subset_union Finset.subset_union_left (by rfl)
  have subS : Walk.savedRegs ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  have tpT : tp ≤ T := by have := lay.point; have := lay.residual; omega
  have h4 := small_le_arithmeticWords₂ m d E
  have wtX : (pwidth t).size ≤ X :=
    ((size_le_self _).trans wt).trans (by omega)
  let saveOps : Ops := [mov Walk.originalT target, mov Walk.savedWidth MV.wt, mov Walk.remaining Walk.fuel]
  have saveRun : RunsW (Layered.block saveOps) (UniformVEnum.WalkInput B t V p s tp vp zp xp n fuel z ops pk) T X := by
    apply RunsW.block
    intro w hT hX a h
    have hi' := cap.trans hT
    have p165 : a 165 = (tp : ℤ) := h.prices.pointPtr
    have p153 : a 153 = (pwidth t : ℤ) := h.prices.pointWidth
    have p175 : a 175 = (fuel : ℤ) := h.fuelVal
    have p44 : a 44 = 0 := h.prices.literals.1
    have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
    simp [saveOps, mov, zero, Walk.originalT, target, Walk.savedWidth, MV.wt, Walk.remaining, Walk.fuel,
      safeBlock, safeOp, Named.Op.lower, bank, Op.eval, Op.instruction, memoryAddresses, operands,
      Finsupp.update_apply, p165, p153, p175, p44, w0,
      show addressBits tp ≤ _ from word_le addrW hX tpT,
      show addressBits (pwidth t) ≤ _ from wtX.trans hX,
      show addressBits fuel ≤ _ from fuelW.trans hX]
    all_goals omega
  have s1 := (saveRun.withFragment (UniformVEnum.saveU B t V p s tp vp zp xp n fuel z ops pk lay)).retain
    subS (fun _ _ _ _ out => out)
  have s2 : FragW (.ifPos Walk.remaining (.whilePos Walk.remaining Walk.iteration) (op (inc ledger))) D
      (UniformVEnum.WalkLive B t V p s tp vp zp xp n z fuel ops pk) (Walk.Frame B t V p s tp vp zp xp n) T X := by
    cases fuel with
    | zero =>
      have ctlD : ctl ∈ D := subI (Finset.mem_union_left _ (by decide : ctl ∈ Walk.iterationRegs))
      apply FragW.no (x := 0) cap (Nat.zero_le X) (by decide : ¬0 < (0 : ℤ)) (fun _ h => h.left) ctlD
        (fun a h => h.keep ((SameOutside.refl DI a).update (Finset.mem_union_left _ (by decide)) 1))
      have wops : bits (ops : ℤ) ≤ X := (Nat.size_le_size (Nat.le_add_right ops _)).trans opsW
      have oneX : bits (1 : ℤ) ≤ X := show 1 ≤ X by omega
      have sub : ({216} : Finset ℕ) ⊆ DI :=
        (by decide : ({216} : Finset ℕ) ⊆ Walk.iterationRegs).trans Finset.subset_union_left
      exact ((addWordW ledger ledger MV.one ops 1 T X cap wops oneX).weaken
        (fun _ h => ⟨h.bill.1, h.frame.literals.2.1⟩) (fun _ => id)).retain (sub.trans subI)
        (fun _ _ h fr _ => h.frame.keep (fr.mono sub))
    | succ k =>
      exact FragW.yes (x := ((k + 1 : ℕ) : ℤ)) cap fuelW (by positivity) (fun _ h => h.left)
        ((walkLoopW₂ B t V p s tp vp zp xp n k z ops pk T X E lay cap mT dT xpT addrW sW wb wt wv
          pkE polyX fuelW opsW pkW).retain subI (fun _ _ _ _ q => q))
  let restoreOps : Ops := [mov target Walk.originalT, mov MV.wt Walk.savedWidth]
  have s3 : RunsW (Layered.block restoreOps) (Walk.Frame B t V p s tp vp zp xp n) T X := by
    apply RunsW.block
    intro w hT hX c h
    have hi' := cap.trans hT
    have c176 : c 176 = (tp : ℤ) := h.homeT
    have c180 : c 180 = (pwidth t : ℤ) := h.homeWidth
    have c44 : c 44 = 0 := h.literals.1
    have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
    simp [restoreOps, mov, zero, target, Walk.originalT, MV.wt, Walk.savedWidth, safeBlock, safeOp,
      Named.Op.lower, bank, Op.eval, Op.instruction, memoryAddresses, operands, Finsupp.update_apply,
      c176, c180, c44, w0, show addressBits tp ≤ _ from word_le addrW hX tpT,
      show addressBits (pwidth t) ≤ _ from wtX.trans hX]
    all_goals omega
  exact (RunsW.after s1 (RunsW.after s2 s3.thenSkip)).withFragment
    (UniformVEnum.walkU B t V p s tp vp zp xp n fuel z ops pk lay)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
