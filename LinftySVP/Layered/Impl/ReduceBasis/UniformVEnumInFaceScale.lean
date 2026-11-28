import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInMetric
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumFace
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumScale

/-! Explicit-window (`FragW`) execution of `Face.body` and `CVP.scaleParts`. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open UniformPrepared (FragmentIn)
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

/-! ### `Face.visit` and `Face.body` -/

set_option maxHeartbeats 400000 in
theorem faceVisitW {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (i : Fin V.length)
    (p s tp vp T X W : ℕ) (r : C5.Run (ℚ × Coeff d))
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T)
    (cells : ∀ (row : Fin m) (col : Fin d), p + row.val * s + 2 * col.val + 2 ≤ T)
    (ptRoom : tp = 0 ∨ tp + 2 * m ≤ T) (facRoom : vp + V.length * d ≤ T)
    (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (lenW : V.length.size ≤ X)
    (wb : width B ≤ W) (wt : pwidth t ≤ W) (wv : zwidth V[i] ≤ W)
    (oldW : Rational.Width r.out.1 (ratioValW m d W))
    (rowW : 2 * rowOperandLimit d W + 1 ≤ X)
    (sumW : 2 * (2 * ratioSumW m d W + 1) + 1 ≤ X)
    (valW : 2 * ratioValW m d W + 1 ≤ X)
    (cwW : UniformPrepared.coeffWords V[i] ≤ X)
    (w7 : 7 ≤ X)
    (opsW : (Face.absorb B t r V[i]).localOps.size ≤ X)
    (pkW : (Face.absorb B t r V[i]).peak.size ≤ X) :
    FragW Face.visit Face.visitWrites
      (fun a => Face.Input B t V p s tp vp a ∧ a 136 = (i.val : ℤ) ∧ Face.Selected r.out a ∧ MV.Ledger a r.localOps r.peak)
      (fun b => Face.Selected (Face.absorb B t r V[i]).out b ∧
        MV.Ledger b (Face.absorb B t r V[i]).localOps (Face.absorb B t r V[i]).peak) T X := by
  let z := V[i]
  let sp := vp + i.val * d
  let n := width B + pwidth t + zwidth z
  let ratio := faceRatio B t z
  let DW := Face.visitWrites
  have il := i.isLt
  have span : i.val * d + d ≤ V.length * d := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d il
  have spT : sp + d ≤ T := by dsimp [sp]; omega
  have abOps : (Face.absorb B t r z).localOps = r.localOps + arithmeticFee n := rfl
  have abPk : (Face.absorb B t r z).peak = max r.peak n := rfl
  have rW : Rational.Width ratio (ratioValW m d W) := faceRatio_width B t z wb wt wv
  let P0 (a : Memory) := Face.Input B t V p s tp vp a ∧ a 136 = (i.val : ℤ) ∧ Face.Selected r.out a ∧ MV.Ledger a r.localOps r.peak
  let P1 (a : Memory) := Face.Input B t V p s tp vp a ∧ Face.Selected r.out a ∧ MV.Ledger a r.localOps r.peak ∧ a 138 = (sp : ℤ)
  let P2 (a : Memory) := P1 a ∧ Rational.Pair a 108 ratio
  let P3 (a : Memory) := P2 a ∧ a 139 = (zwidth z : ℤ)
  let P4 (a : Memory) := P2 a ∧ a widthArg.val = (n : ℤ)
  let P5 (a : Memory) := Face.Input B t V p s tp vp a ∧ Face.Selected r.out a ∧ a 138 = (sp : ℤ) ∧
    Rational.Pair a 108 ratio
  have s1 : FragW (Layered.block [.mul 138 136 rank, .add 138 facets 138]) DW P0 P1 T X := by
    apply ((facetOffsetW 138 136 vp d i.val T X cap addrW spT
      ((Nat.size_le_size il.le).trans lenW) (by decide)).weaken (P' := P0)
      (fun _ h => ⟨h.1.matrix.columns, h.1.listPtr, h.2.1⟩) (fun _ => id)).retain (by decide)
    intro _ _ h fr ptr
    exact ⟨h.1.keep (fr.mono (by decide)), h.2.2.1.keep fr (by decide) (by decide) (by decide) (by decide),
      h.2.2.2.keep fr (by decide) (by decide), ptr⟩
  have s2 : FragW (ratioCode target 138) DW P1 P2 T X := by
    apply ((ratioCodeW B t z target 138 p s tp sp T X W (by decide) (by decide) cap mT dT cells ptRoom
      (Or.inr spT) addrW sW wb wt wv rowW sumW).weaken (P' := P1)
      (fun a h => ⟨h.1.matrix, h.1.point, h.1.vecs i, h.1.pointPtr, h.2.2.2, h.1.literals⟩) (fun _ => id)).retain
      (by decide : locals 112 ⊆ DW)
    intro a b h fr out
    exact ⟨⟨h.1.keep (fr.mono (by decide)), h.2.1.keep fr (by decide) (by decide) (by decide) (by decide),
      h.2.2.1.keep fr (by decide) (by decide), (fr 138 (by decide)).trans h.2.2.2⟩, out⟩
  have s3 : FragW (coeffWidth 138 139) DW P2 P3 T X := by
    apply ((FragW.ofIn (UniformPrepared.coeffWidthIn 138 139 sp T X z (by decide) (by decide) (by decide) (by decide)
      cap (Or.inr spT) addrW cwW) le_rfl le_rfl).weaken (P' := P2)
      (fun a h => ⟨h.1.1.literals, h.1.1.matrix.columns, h.1.2.2.2, h.1.1.vecs i⟩) (fun _ => id)).retain
      (by decide : insert 139 (locals 67) ⊆ DW)
    intro a b h fr out
    exact ⟨⟨⟨h.1.1.keep (fr.mono (by decide)), h.1.2.1.keep fr (by decide) (by decide) (by decide) (by decide),
      h.1.2.2.1.keep fr (by decide) (by decide), (fr 138 (by decide)).trans h.1.2.2.2⟩,
      keepPair fr (by decide) (by decide) h.2⟩, out⟩
  have s4 : FragW (Layered.block [.add widthArg MV.wb MV.wt, .add widthArg widthArg 139]) DW P3 P4 T X := by
    have wide : n.size ≤ X := (Nat.size_le_size (le_max_right ..)).trans (abPk ▸ pkW)
    apply ((widthArgW (width B) (pwidth t) [(139, zwidth z)] T X cap wide
      (by simp [List.forall_mem_singleton, widthArg])).weaken (P' := P3)
      (fun _ h => ⟨h.1.1.1.basisWidth, h.1.1.1.pointWidth, by simpa using h.2⟩)
      (fun _ => id)).retain (by decide)
    intro _ _ h fr arg
    exact ⟨⟨⟨h.1.1.1.keep (fr.mono (by decide)), h.1.1.2.1.keep fr (by decide) (by decide) (by decide) (by decide),
      h.1.1.2.2.1.keep fr (by decide) (by decide), (fr 138 (by decide)).trans h.1.1.2.2.2⟩,
      keepPair fr (by decide) (by decide) h.1.2⟩, arg⟩
  have s5 : FragW charge DW P4 P5 T X := by
    apply ((cvpChargeW n r.localOps r.peak T X cap w7 (abOps ▸ opsW) (abPk ▸ pkW)).weaken (P' := P4)
      (fun a h => ⟨h.2, h.1.1.2.2.1, h.1.1.1.literals⟩) (fun _ _ => trivial)).retain (by decide : billWrites ⊆ DW)
    intro a b h fr _
    exact ⟨h.1.1.1.keep (fr.mono (by decide)), h.1.1.2.1.keep fr (by decide) (by decide) (by decide) (by decide),
      (fr 138 (by decide)).trans h.1.1.2.2.2, keepPair fr (by decide) (by decide) h.1.2⟩
  have s6 : FragW Face.chooseCode DW P5 (fun _ => True) T X := by
    have yesBlk : FragW (Layered.block (qmov Face.ratio metric ++ [mov Face.winner 138])) DW P5 (fun _ => True) T X := by
      apply FragW.block
      · intro w hT hX a h
        have z0 : a 44 = 0 := h.1.literals.1
        have qn : a 108 = ratio.num := h.2.2.2.num
        have qd : a 109 = (ratio.den : ℤ) := h.2.2.2.den
        have p138 : a 138 = (sp : ℤ) := h.2.2.1
        have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
        have wn : bits ratio.num ≤ (w.env 0).width := rW.num.trans (by omega)
        have wd : addressBits ratio.den ≤ (w.env 0).width := rW.den.trans (by omega)
        have wsp : addressBits sp ≤ (w.env 0).width := word_le addrW hX (by omega)
        simp [qmov, mov, zero, Face.ratio, metric, Face.winner, safeBlock, safeOp, Named.Op.lower, bank,
          Op.eval, Op.instruction, memoryAddresses, operands, Finsupp.update_apply, z0, qn, qd, p138, w0, wn, wd, wsp]
        all_goals omega
      · intro a _
        exact ⟨evalBlock_frame (by
          simp [DW, Face.visitWrites, Face.writes, locals, qmov, mov, Face.ratio, Face.winner, writesIn,
            Named.Op.lower, bank, Op.writeAddress]), trivial⟩
    exact cvpQltW Face.ratio metric r.out.1 ratio (ratioValW m d W) T X
      (by decide) (by decide) (by decide) (by decide) cap oldW rW valW
      (by decide) (by decide) (fun _ h => h.2.1.ratioVal) (fun _ h => h.2.2.2)
      (fun a b h fr => ⟨h.1.keep (fr.mono (by decide)), h.2.1.keep fr (by decide) (by decide) (by decide) (by decide),
        (fr 138 (by decide)).trans h.2.2.1, keepPair fr (by decide) (by decide) h.2.2.2⟩)
      (fun _ _ => trivial) (fun _ => yesBlk) (fun _ => (FragW.skip DW _ T X).weaken (fun _ => id) (fun _ _ => trivial))
  exact (s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (FragW.skip DW _ T X))))))).withFragment
    (UniformVEnum.faceVisitU B t V i p s tp vp r)

theorem faceW {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp ops pk T X W : ℕ)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T)
    (cells : ∀ (row : Fin m) (col : Fin d), p + row.val * s + 2 * col.val + 2 ≤ T)
    (ptRoom : tp = 0 ∨ tp + 2 * m ≤ T) (facRoom : vp + V.length * d ≤ T)
    (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (wb : width B ≤ W) (wt : pwidth t ≤ W) (wv : ∀ v ∈ V, zwidth v ≤ W)
    (rowW : 2 * rowOperandLimit d W + 1 ≤ X)
    (sumW : 2 * (2 * ratioSumW m d W + 1) + 1 ≤ X)
    (valW : 2 * ratioValW m d W + 1 ≤ X)
    (cwW : ∀ v ∈ V, UniformPrepared.coeffWords v ≤ X)
    (w7 : 7 ≤ X)
    (opsW : (ops + (C5.face B t V).localOps).size ≤ X)
    (pkW : (max pk (C5.face B t V).peak).size ≤ X) :
    FragW Face.body Face.writes
      (fun a => Face.Input B t V p s tp vp a ∧ MV.Ledger a ops pk)
      (fun b => Face.Selected (C5.face B t V).out b ∧
        MV.Ledger b (ops + (C5.face B t V).localOps) (max pk (C5.face B t V).peak) ∧
        Face.Borrow vp d V.length b) T X := by
  let res := Face.scanned B t V ops pk
  let I (k : ℕ) (u : Memory) := Face.Input B t V p s tp vp u ∧ Face.Selected (res k).out u ∧
    MV.Ledger u (res k).localOps (res k).peak
  have lenW : V.length.size ≤ X :=
    (Nat.size_le_size ((face_localOps_ge_len B t V).trans (Nat.le_add_left _ ops))).trans opsW
  have visit (i : Fin V.length) : FragW Face.visit Face.visitWrites
      (fun u => I i.val u ∧ u 136 = (i.val : ℤ) ∧ u 137 = ((V.length - i.val : ℕ) : ℤ) ∧ u 45 = 1)
      (I (i.val + 1)) T X := by
    have hm := face_scanned_mono B t V ops pk (i.val + 1) i.isLt
    have e := Face.scanned_next B t V ops pk i
    have hOps : (Face.absorb B t (res i.val) V[i]).localOps.size ≤ X :=
      (Nat.size_le_size (e ▸ hm.1)).trans opsW
    have hPk : (Face.absorb B t (res i.val) V[i]).peak.size ≤ X :=
      (Nat.size_le_size (e ▸ hm.2)).trans pkW
    have oldW := face_scanned_width B t V ops pk wb wt wv i.val i.isLt.le
    apply ((faceVisitW B t V i p s tp vp T X W (res i.val) cap mT dT cells ptRoom facRoom addrW sW lenW
      wb wt (wv _ (List.getElem_mem i.isLt)) oldW rowW sumW valW (cwW _ (List.getElem_mem i.isLt))
      w7 hOps hPk).weaken (fun _ h => ⟨h.1.1, h.2.1, h.1.2⟩) (fun _ => id)).retain (by rfl)
    intro a b h fr v
    exact ⟨h.1.1.keep (fr.mono Face.visit_sub), by simpa only [res, Face.scanned_next] using v⟩
  have lp := FragW.times 136 137 count Face.visit V.length T X I Face.visitWrites
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun k _ _ fr v => ⟨v.1.keep (fr.mono (by decide)), v.2.1.keep fr (by decide) (by decide) (by decide) (by decide),
      v.2.2.keep fr (by decide) (by decide)⟩) cap (max_le (by omega) lenW) visit
  let os := qset Face.ratio 0 ++ [.const Face.winner 0]
  have ini : FragW (Layered.block os) Face.writes
      (fun a => Face.Input B t V p s tp vp a ∧ MV.Ledger a ops pk)
      (fun b => I 0 b ∧ b count.val = (V.length : ℤ) ∧ b 44 = 0 ∧ b 45 = 1) T X := by
    apply FragW.block
    · intro w hT hX _ _
      have w1 : bits (1 : ℤ) ≤ (w.env 0).width := (by decide : bits (1 : ℤ) = 1) ▸ ((by omega : 1 ≤ X).trans hX)
      simp [os, qset, Face.ratio, Face.winner, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction,
        memoryAddresses, operands, show bits (0 : ℤ) ≤ _ from Nat.zero_le _, w1] <;> omega
    · intro a h
      let b := evalBlock os a
      have fr : SameOutside {132, 133, 134} a b :=
        evalBlock_frame (by simp [os, qset, Face.ratio, Face.winner, writesIn, Named.Op.lower, bank, Op.writeAddress])
      have f := fr.mono (by decide : ({132, 133, 134} : Finset ℕ) ⊆ Face.writes)
      have k := h.1.keep f
      have old : Face.Selected ((0, 0) : ℚ × Coeff d) b := by
        refine ⟨?_, 0, ?_, Or.inl ⟨rfl, rfl⟩⟩
        · constructor <;> simp [b, os, qset, Face.ratio, Face.winner, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply]
        · simp [b, os, qset, Face.ratio, Face.winner, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply]
      exact ⟨f, ⟨k, old, h.2.keep fr (by decide) (by decide)⟩, k.listLen, k.literals.1, k.literals.2.1⟩
  have all := ini.seq ((lp.retain (by decide : cursors 136 137 ∪ Face.visitWrites ⊆ Face.writes) (fun _ _ _ _ v => v)).seq
    (FragW.skip Face.writes _ T X))
  exact all.withFragment (UniformVEnum.faceU B t V p s tp vp ops pk)

/-! ### `CVP.scaleParts` -/

theorem scaleW (q : ℚ) (hq : 0 ≤ q) (d T X W : ℕ)
    (cap : 257 ≤ T) (qw : Rational.Width q W) (wX : max 2 W ≤ X)
    (kW : (⌈q⌉₊).size + 1 ≤ X) (dW : d + 1 ≤ X) :
    FragW (seqs CVP.scaleParts) CVP.scaleWrites (UniformVEnum.ScaleInput q d) (UniformVEnum.ScaleOutput q d) T X := by
  let os : Ops := [.sub 179 zero Face.ratio, .ediv 179 179 (Face.ratio + 1), .sub 179 zero 179]
  let z := -((-q.num) / (q.den : ℤ))
  let k := (⌈q⌉₊).size
  let K (u : Memory) := u rank.val = (d : ℤ) ∧ Literals u
  have keepK {a b} {E : Finset ℕ} (h : K a) (sub : E ⊆ CVP.scaleWrites) (fr : SameOutside E a b) : K b :=
    let f := fr.mono sub
    ⟨(f _ (by decide)).trans h.1, ⟨(f 44 (by decide)).trans h.2.1, (f 45 (by decide)).trans h.2.2.1,
      (f 46 (by decide)).trans h.2.2.2⟩⟩
  have hcb := ceil_div_bits hq qw
  have twoX : 2 ≤ X := (le_max_left ..).trans wX
  have WX : W ≤ X := (le_max_right ..).trans wX
  have first : FragW (Layered.block os) CVP.scaleWrites (UniformVEnum.ScaleInput q d) (fun u => K u ∧ u 179 = z) T X := by
    apply FragW.block
    · intro w hT hX u h
      have hn : bits q.num ≤ (w.env 0).width := (qw.num.trans WX).trans hX
      have hd : addressBits q.den ≤ (w.env 0).width := (qw.den.trans WX).trans hX
      have hneg : bits (-q.num) ≤ (w.env 0).width := by simpa [bits, FasterSVP.RAM.bits] using hn
      have hdv : bits ((-q.num) / (q.den : ℤ)) ≤ (w.env 0).width := (hcb.1.trans WX).trans hX
      have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
      simp [os, zero, Face.ratio, safeBlock, safeOp, Named.Op.lower, bank, Op.eval, Op.instruction,
        memoryAddresses, operands, Finsupp.update_apply, h.1.num, h.1.den, h.2.2.1, hn, hd, hneg, hdv, w0]
      all_goals omega
    · intro u h
      have fr := evalBlock_frame (m := u) (d := CVP.scaleWrites) (ops := os)
        (by simp [os, CVP.scaleWrites, writesIn, Named.Op.lower, bank, Op.writeAddress])
      exact ⟨fr, keepK h.2 (by rfl) fr, by
        simp [os, z, Face.ratio, zero, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply,
          h.1.num, h.1.den, h.2.2.1]⟩
  have meter : FragW (bitLength 179 CVP.levels) CVP.scaleWrites
      (fun u => K u ∧ u 179 = z) (fun u => K u ∧ u CVP.levels.val = (k : ℤ)) T X := by
    apply ((FragW.ofIn (UniformPrepared.bitLengthIn 179 CVP.levels z) cap (max_le twoX (hcb.2.1.trans WX))).weaken
      (P' := fun u => K u ∧ u 179 = z) (fun _ h => ⟨h.1.2, h.2⟩) (fun _ => id)).retain (by decide)
    intro a b h fr v
    exact ⟨keepK h.1 (by decide) fr, by simpa only [z, k, bits, FasterSVP.RAM.bits, ceil_size hq] using v⟩
  have sc : FragW (powerTwo CVP.levels Walk.scale) CVP.scaleWrites
      (fun u => K u ∧ u CVP.levels.val = (k : ℤ)) (fun u => K u ∧ u CVP.levels.val = (k : ℤ)) T X := by
    apply ((powerTwoValW CVP.levels Walk.scale k T X (by decide) (by decide) cap kW).weaken
      (P' := fun u => K u ∧ u CVP.levels.val = (k : ℤ)) (fun _ h => ⟨h.2, h.1.2⟩) (fun _ => id)).retain (by decide)
    intro a b h fr _
    exact ⟨keepK h.1 (by decide) fr, (fr _ (by decide)).trans h.2⟩
  have incL : FragW (op (inc CVP.levels)) CVP.scaleWrites (fun u => K u ∧ u CVP.levels.val = (k : ℤ)) K T X := by
    have wk : bits (k : ℤ) ≤ X := (size_le_self k).trans (by omega)
    exact ((addWordW CVP.levels CVP.levels MV.one k 1 T X cap wk (show 1 ≤ X by omega)).weaken
      (fun _ h => ⟨h.2, h.1.2.2.1⟩) (fun _ => id)).retain (by decide)
      (fun _ _ h fr _ => keepK h.1 (by decide) fr)
  have fuel : FragW (powerTwo rank Walk.fuel) CVP.scaleWrites K (fun _ => True) T X :=
    (powerTwoValW rank Walk.fuel d T X (by decide) (by decide) cap dW).retain
      (by decide : ({52, Walk.fuel.val, ctl} : Finset ℕ) ⊆ CVP.scaleWrites) (fun _ _ _ _ _ => trivial)
  exact (first.seq (meter.seq (sc.seq (incL.seq (fuel.seq (FragW.skip CVP.scaleWrites _ T X)))))).withFragment
    (UniformVEnum.scaleU q hq d)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
