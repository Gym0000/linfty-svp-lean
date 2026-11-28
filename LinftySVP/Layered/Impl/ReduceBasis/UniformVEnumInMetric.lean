import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInCVPModel
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInCharge
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPosition
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedCoeffMeter
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedBitLength
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRational
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedWordBounds
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedVectorBounds
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumMetric
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumResidual
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumVectors
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLayerParts
import LinftySVP.Layered.Impl.Grid.Link

/-! Reusable explicit-window (`FragW`) kernels for the CVPP stack:
rational reads (including null points), `qlt`, `charge`, value-width `powerTwo`,
`positionRow`, `ratioCode`, `pointWidth`, `residualTo`, `fillZero`, and `subScaled`. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open UniformPrepared (FragmentIn)
open UniformVEnum (Blend PrefixFrame VecInput)
open private UniformVEnum.blendU UniformVEnum.blendRow UniformVEnum.vectorRow from
  LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumVectors
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

/-! ### Link equivalence and `RunsW` / `FragW` helpers -/

theorem FragW.append {xs ys : List Text} {D P Q S T X}
    (f : FragW (seqs xs) D P Q T X) (g : FragW (seqs ys) D Q S T X) :
    FragW (seqs (xs ++ ys)) D P S T X :=
  (f.seq g).equiv (fun pc => (Impl.Grid.Link.fragment_seq ..).trans (MV.fragment_append xs ys pc).symm)

/-! ### Rational arithmetic -/

private theorem qbinW {T X W : ℕ} {D : Finset ℕ} {P Q : Memory → Prop}
    (k : Rational.Kind) (dst a b : R) (x y : ℚ)
    (cap : 257 ≤ T) (wide : 2 * W + 1 ≤ X) (hx : Rational.Width x W) (hy : Rational.Width y W)
    (read : ∀ u, P u → Literals u ∧ Rational.Pair u a.val x ∧ Rational.Pair u b.val y)
    (keep : ∀ u v, P u → SameOutside (insert dst.val (insert (dst.val + 1) (locals 44))) u v →
      Rational.Pair v dst.val (k.value x y) → Q v)
    (ad : (a + 1).val = a.val + 1 := by decide) (bd : (b + 1).val = b.val + 1 := by decide)
    (dd : (dst + 1).val = dst.val + 1 := by decide)
    (ah : 49 < a.val := by decide) (bh : 49 < b.val := by decide) (dh : 49 < dst.val := by decide)
    (sub : insert dst.val (insert (dst.val + 1) (locals 44)) ⊆ D := by decide) :
    FragW (qbin k dst a b) D P Q T X :=
  ((FragW.ofIn (UniformPrepared.qbinIn k dst a b x y W hx hy ad bd dd ah bh dh) cap wide).weaken
    read (fun _ => id)).retain sub keep

/-! ### `qlt` and `charge` wrappers for CVP -/

theorem cvpQltW {yes no : Text} {D : Finset ℕ} {P Q : Memory → Prop} (a b : R) (x y : ℚ) (W T X : ℕ)
    (aa : (a + 1).val = a.val + 1) (bb : (b + 1).val = b.val + 1) (ah : 49 < a.val) (bh : 49 < b.val)
    (cap : 257 ≤ T) (hx : Rational.Width x W) (hy : Rational.Width y W) (wide : 2 * W + 1 ≤ X)
    (sub : ({47, 48, 49} : Finset ℕ) ⊆ D) (hc : ctl ∈ D)
    (left : ∀ u, P u → Rational.Pair u a.val x) (right : ∀ u, P u → Rational.Pair u b.val y)
    (stableP : ∀ u v, P u → SameOutside {47, 48, 49} u v → P v)
    (stableQ : ∀ u, Q u → Q (u.update ctl 1))
    (on : x < y → FragW yes D P Q T X) (off : ¬x < y → FragW no D P Q T X) :
    FragW (MV.qlt a b yes no) D P Q T X :=
  qltW a b x y W T X aa bb ah bh cap hx hy wide left right sub hc stableP stableQ on off

theorem cvpChargeW (n ops pk T X : ℕ) (cap : 257 ≤ T) (_w7 : 7 ≤ X)
    (opsW : (ops + arithmeticFee n).size ≤ X) (pkW : (max pk n).size ≤ X) :
    FragW charge billWrites
      (fun u => u widthArg.val = (n : ℤ) ∧ Ledger u ops pk ∧ Literals u)
      (fun u => Ledger u (ops + arithmeticFee n) (max pk n)) T X :=
  chargeW n ops pk (ops + arithmeticFee n) T X cap le_rfl opsW ((Nat.size_le_size (le_max_left pk n)).trans pkW)
    _ (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2)

/-! ### Value-width `powerTwo` (does not require `2^n ≤ T`) -/

theorem powerTwoValW (arg dst : R) (n T X : ℕ) (dh : 52 < dst.val) (ad : arg.val ≠ dst.val)
    (cap : 257 ≤ T) (powW : n + 1 ≤ X) :
    FragW (powerTwo arg dst) {52, dst.val, ctl}
      (fun u => u arg.val = (n : ℤ) ∧ Literals u)
      (fun v => v dst.val = ((2 ^ n : ℕ) : ℤ)) T X :=
  powerTwoW arg dst n T X dh ad cap powW

/-! ### `positionRow` with explicit `s.size ≤ X` (no `s ≤ T` needed) -/

theorem positionRowW {m d} (B : Mat m d) (z : Coeff d) (i : Fin m) (p pitch zp T X L : ℕ)
    (row zz : R) (rh : 100 ≤ row.val) (zh : 100 ≤ zz.val)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T)
    (cells : ∀ j : Fin d, p + i.val * pitch + 2 * j.val + 2 ≤ T)
    (vecRoom : zp = 0 ∨ zp + d ≤ T)
    (addrW : T.size ≤ X) (sW : d = 0 ∨ pitch.size ≤ X)
    (wb : width B ≤ L) (wz : zwidth z ≤ L) (numW : 2 * rowOperandLimit d L + 1 ≤ X) :
    FragW (positionRow row zz) (locals 100) (UniformPreparedScore.RowIn B z i p pitch zp row zz)
      (fun b => Rational.Pair b 90 (position B z i)) T X := by
  let K := rowOperandLimit d L
  let D := locals 100
  let W := (D.erase 92).erase 93
  let f (j : Fin d) := B i j * (z j : ℚ)
  let Inv (k : ℕ) (a : Memory) := UniformPreparedScore.RowIn B z i p pitch zp row zz a ∧ Rational.Pair a 90 (qsum f k)
  let body := seqs [basisCell 94 row 92, getZ 96 zz 92, op (.const 97 1), qbin .mul 98 94 96, qbin .add 90 90 98]
  have sub : W ⊆ D := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have Lk : L ≤ K := by dsimp [K, rowOperandLimit]; omega
  have oneX : 1 ≤ X := by omega
  have keepRow {a b} {E : Finset ℕ} (h : UniformPreparedScore.RowIn B z i p pitch zp row zz a)
      (e : E ⊆ D) (fr : SameOutside E a b) : UniformPreparedScore.RowIn B z i p pitch zp row zz b :=
    h.keep rh zh (fr.mono e)
  have step (j : Fin d) : FragW body W
      (fun u => Inv j.val u ∧ u 92 = (j.val : ℤ) ∧ u 93 = ((d - j.val : ℕ) : ℤ) ∧ u 45 = 1) (Inv (j.val + 1)) T X := by
    have psW : pitch.size ≤ X := by
      rcases sW with rfl | h
      · exact Fin.elim0 j
      · exact h
    have bW := SlideArrayCost.widthAt B i j wb
    have zW := MV.coeff_word z j wz
    let P0 (a : Memory) := Inv j.val a ∧ a 92 = (j.val : ℤ) ∧ a 93 = ((d - j.val : ℕ) : ℤ) ∧ a 45 = 1
    let P1 (a : Memory) := Inv j.val a ∧ a 92 = (j.val : ℤ) ∧ Rational.Pair a 94 (B i j)
    let P2 (a : Memory) := Inv j.val a ∧ Rational.Pair a 94 (B i j) ∧ a 96 = z j
    let P3 (a : Memory) := Inv j.val a ∧ Rational.Pair a 94 (B i j) ∧ Rational.Pair a 96 (z j : ℚ)
    let P4 (a : Memory) := Inv j.val a ∧ Rational.Pair a 98 (f j)
    have s1 : FragW (basisCell 94 row 92) W P0 P1 T X := by
      by_cases hp : 257 < p
      swap; · exact FragW.vacuous (fun a h => hp h.1.1.basisAt.above)
      apply ((FragW.ofIn (UniformPrepared.basisCellIn 94 row 92 p pitch i.val j.val T X (B i j)
        (by decide) (by decide) (by decide) hp (cells j) addrW
        ((Nat.size_le_size (i.isLt.le.trans mT)).trans addrW) psW (MV.width_mono bW (by omega))) le_rfl le_rfl).weaken
        (P' := P0) (fun a h => ⟨h.1.1.basisAt.first, h.1.1.basisAt.pitch, h.1.1.idx, h.2.1, h.1.1.lit.2.1, h.1.1.basisAt.cell i j⟩)
        (fun _ => id)).retain (by decide : pairWrites 94 ⊆ W)
      intro a b h fr q
      exact ⟨⟨keepRow h.1.1 (by decide) fr, keepPair fr (by decide) (by decide) h.1.2⟩, (fr 92 (by decide)).trans h.2.1, q⟩
    have s2 : FragW (getZ 96 zz 92) W P1 P2 T X := by
      by_cases hp : zp = 0 ∨ 257 < zp ∧ zp + j.val < T
      swap
      · apply FragW.vacuous; intro a h
        apply hp
        rcases h.1.1.coeff with ⟨rfl, _⟩ | ⟨hi, _⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hi, by rcases vecRoom with rfl | h' <;> have := j.isLt <;> omega⟩
      apply ((FragW.ofIn (UniformPrepared.getZIn 96 zz 92 zp j.val T X (z j) cap hp addrW
        ((SlideMemory.digit_le_width z j).trans (wz.trans (by omega)))) le_rfl le_rfl).weaken
        (P' := P1) (fun a h => ⟨h.1.1.ptr, h.2.1, by
          rcases h.1.1.coeff with ⟨rfl, rfl⟩ | ⟨hi, rd⟩
          · simp
          · simp [show zp ≠ 0 by omega, rd j]⟩) (fun _ => id)).retain (by decide : insert 96 (locals 50) ⊆ W)
      intro a b h fr cz
      exact ⟨⟨keepRow h.1.1 (by decide) fr, keepPair fr (by decide) (by decide) h.1.2⟩,
        keepPair fr (by decide) (by decide) h.2.2, cz⟩
    have s3 : FragW (op (.const 97 1)) W P2 P3 T X := by
      apply (FragW.ofIn (constIn 97 1 T X cap (by change bits (1 : ℤ) ≤ X; have : bits (1 : ℤ) = 1 := rfl; omega) P2) le_rfl le_rfl).retain
        (by decide : ({97} : Finset ℕ) ⊆ W)
      intro a b h fr c97
      exact ⟨⟨keepRow h.1.1 (by decide) fr, keepPair fr (by decide) (by decide) h.1.2⟩,
        keepPair fr (by decide) (by decide) h.2.1, ⟨(fr 96 (by decide)).trans h.2.2, c97⟩⟩
    have s4 : FragW (qbin .mul 98 94 96) W P3 P4 T X := by
      refine qbinW .mul 98 94 96 _ _ cap numW (MV.width_mono bW Lk) (MV.width_mono zW Lk)
        (fun _ h => ⟨h.1.1.lit, h.2.1, h.2.2⟩) ?_
      intro a b h fr prod
      exact ⟨⟨keepRow h.1.1 (by decide) fr, keepPair fr (by decide) (by decide) h.1.2⟩, prod⟩
    have wl : Rational.Width (qsum f j.val) K :=
      MV.width_mono (MV.row_prefix_width B z i j.val j.isLt.le wb wz) (Nat.le_add_right ..)
    have wr : Rational.Width (f j) K :=
      MV.width_mono (MV.width_times bW zW) (by dsimp [K, rowOperandLimit]; omega)
    have s5 : FragW (qbin .add 90 90 98) W P4 (Inv (j.val + 1)) T X := by
      refine qbinW .add 90 90 98 _ _ cap numW wl wr (fun _ h => ⟨h.1.1.lit, h.1.2, h.2⟩) ?_
      intro a b h fr out
      exact ⟨keepRow h.1.1 (by decide) fr, qsum_next f j ▸ out⟩
    exact s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (FragW.skip W _ T X)))))
  have lp := FragW.times 92 93 rank body d T X Inv W (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (fun _ _ _ fr h => ⟨keepRow h.1 (by decide) fr, keepPair fr (by decide) (by decide) h.2⟩)
    cap (max_le oneX ((Nat.size_le_size dT).trans addrW)) step
  have ini : FragW (Layered.block (qset 90 0)) D (UniformPreparedScore.RowIn B z i p pitch zp row zz)
      (fun u => Inv 0 u ∧ u rank.val = (d : ℤ) ∧ u 44 = 0 ∧ u 45 = 1) T X := by
    apply FragW.block
    · intro w hT hX u _
      have hi := cap.trans hT
      have w1 : bits (1 : ℤ) ≤ (w.env 0).width := (by decide : bits (1 : ℤ) = 1) ▸ (oneX.trans hX)
      simp [qset, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, memoryAddresses, operands,
        show bits (0 : ℤ) ≤ _ from Nat.zero_le _, w1] <;> omega
    · intro u h
      obtain ⟨_, fr, zq⟩ := zeroPair 90 u (by decide)
      have fD : SameOutside D u (evalBlock (qset 90 0) u) := fr.mono (by decide)
      have h' := keepRow h (by rfl) fD
      exact ⟨fD, ⟨h', by simpa using zq⟩, h'.basisAt.columns, h'.lit.1, h'.lit.2.1⟩
  have path := ini.seq ((lp.retain (by decide : cursors 92 93 ∪ W ⊆ D) (fun _ _ _ _ h => h)).seq (FragW.skip D _ T X))
  exact path.withSpec (fun v h => positionRow_path B z i p pitch zp row zz rh zh v h.basisAt h.coeff h.ptr h.idx h.lit)

/-! ### `ratioCode` in an explicit window -/

theorem ratioCodeW {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (tr zr : R) (p s tp zp T X W : ℕ)
    (th : 112 ≤ tr.val) (zh : 112 ≤ zr.val)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T)
    (cells : ∀ (i : Fin m) (j : Fin d), p + i.val * s + 2 * j.val + 2 ≤ T)
    (ptRoom : tp = 0 ∨ tp + 2 * m ≤ T) (vecRoom : zp = 0 ∨ zp + d ≤ T)
    (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (wb : width B ≤ W) (wt : pwidth t ≤ W) (wz : zwidth z ≤ W)
    (rowW : 2 * rowOperandLimit d W + 1 ≤ X)
    (sumW : 2 * (2 * ratioSumW m d W + 1) + 1 ≤ X) :
    FragW (ratioCode tr zr) (locals 112) (MetricInput B t z tr zr p s tp zp)
      (fun v => Rational.Pair v 108 (faceRatio B t z)) T X := by
  let K := MetricInput B t z tr zr p s tp zp
  let D := locals 112
  let WR := (D.erase 100).erase 101
  let f (i : Fin m) := t i * position B z i
  let g (i : Fin m) := (position B z i) ^ 2
  let I (j k : ℕ) (u : Memory) := K u ∧ Rational.Pair u 108 (qsum f j) ∧ Rational.Pair u 110 (qsum g k)
  let S := ratioSumW m d W
  have oneX : 1 ≤ X := by omega
  have qW : 2 * S + 1 ≤ X := by dsimp [S]; omega
  have keepK {u v} {E : Finset ℕ} (h : K u) (sub : E ⊆ D) (fr : SameOutside E u v) : K v :=
    h.keep (by decide : 112 ≤ 160) th zh (fr.mono sub)
  have keepI {u v j k} {E : Finset ℕ} (h : I j k u) (sub : E ⊆ D) (fr : SameOutside E u v)
      (ha : 108 ∉ E) (hb : 109 ∉ E) (hc : 110 ∉ E) (hd : 111 ∉ E) : I j k v :=
    ⟨keepK h.1 sub fr, keepPair fr ha hb h.2.1, keepPair fr hc hd h.2.2⟩
  let row := seqs [positionRow 100 zr, getQ 102 tr 100, qbin .mul 104 102 rowValue,
    qbin .add metric metric 104, qbin .mul 106 rowValue rowValue, qbin .add 110 110 106]
  have each (i : Fin m) : FragW row WR
      (fun u => I i.val i.val u ∧ u 100 = (i.val : ℤ) ∧ u 101 = ((m - i.val : ℕ) : ℤ) ∧ u 45 = 1)
      (I (i.val + 1) (i.val + 1)) T X := by
    have sW' := sW.resolve_left (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
    let P0 (u : Memory) := I i.val i.val u ∧ u 100 = (i.val : ℤ) ∧ u 101 = ((m - i.val : ℕ) : ℤ) ∧ u 45 = 1
    let P1 (u : Memory) := I i.val i.val u ∧ u 100 = (i.val : ℤ) ∧ Rational.Pair u 90 (position B z i)
    let P2 (u : Memory) := I i.val i.val u ∧ Rational.Pair u 90 (position B z i) ∧ Rational.Pair u 102 (t i)
    let P3 (u : Memory) := I i.val i.val u ∧ Rational.Pair u 90 (position B z i) ∧ Rational.Pair u 104 (f i)
    let P4 (u : Memory) := I (i.val + 1) i.val u ∧ Rational.Pair u 90 (position B z i)
    let P5 (u : Memory) := I (i.val + 1) i.val u ∧ Rational.Pair u 106 (g i)
    have s1 : FragW (positionRow 100 zr) WR P0 P1 T X := by
      apply ((positionRowW B z i p s zp T X W 100 zr (by decide) (by omega) cap mT dT (cells i) vecRoom addrW sW' wb wz rowW).weaken
        (P' := P0) (fun u h => ⟨h.1.1.matrix, h.1.1.vector, h.1.1.vectorPtr, h.2.1, h.1.1.literals⟩) (fun _ => id)).retain
        (by decide : locals 100 ⊆ WR)
      intro a b h fr out
      exact ⟨keepI h.1 (by decide) fr (by decide) (by decide) (by decide) (by decide), (fr 100 (by decide)).trans h.2.1, out⟩
    have tiW : Rational.Width (t i) X :=
      MV.width_mono (MV.point_word t i wt) (by unfold rowOperandLimit at rowW; omega)
    have s2 : FragW (getQ 102 tr 100) WR P1 P2 T X := by
      apply (getQW 102 tr 100 tp i.val T X (t i) (by decide) (by decide) (by omega) cap
        (ptRoom.imp id (fun h => by have := i.isLt; omega)) addrW tiW oneX P1
        (fun _ h => h.1.1.pointPtr) (fun _ h => h.2.1) (fun _ h => h.1.1.literals.2.1)
        (fun _ h => h.1.1.point.cell i)).retain
        (by decide : pairWrites 102 ⊆ WR)
      intro a b h fr out
      exact ⟨keepI h.1 (by decide) fr (by decide) (by decide) (by decide) (by decide),
        keepPair fr (by decide) (by decide) h.2.2, out⟩
    have termS : ratioTermW d W ≤ S := by
      have := Nat.le_mul_of_pos_left (ratioTermW d W + 1) (Nat.zero_lt_of_lt i.isLt)
      dsimp [S, ratioSumW]; omega
    have pW : Rational.Width (position B z i) S :=
      MV.width_mono (MV.position_width B z i wb wz) ((by unfold ratioTermW; omega : _ ≤ ratioTermW d W).trans termS)
    have tW : Rational.Width (t i) S :=
      MV.width_mono (MV.point_word t i wt) ((by unfold ratioTermW; omega : W ≤ ratioTermW d W).trans termS)
    have s3 : FragW (qbin .mul 104 102 rowValue) WR P2 P3 T X := by
      refine qbinW .mul 104 102 90 _ _ cap qW tW pW (fun _ h => ⟨h.1.1.literals, h.2.2, h.2.1⟩) ?_
      intro a b h fr out
      exact ⟨keepI h.1 (by decide) fr (by decide) (by decide) (by decide) (by decide),
        keepPair fr (by decide) (by decide) h.2.1, out⟩
    have s4 : FragW (qbin .add metric metric 104) WR P3 P4 T X := by
      refine qbinW .add 108 108 104 _ _ cap qW
        (ratio_dot_prefix_width B t z i.val i.isLt.le wb wt wz)
        (MV.width_mono (ratio_f_width B t z i wb wt wz) termS)
        (fun _ h => ⟨h.1.1.literals, h.1.2.1, h.2.2⟩) ?_
      intro a b h fr out
      exact ⟨⟨keepK h.1.1 (by decide) fr, qsum_next f i ▸ out, keepPair fr (by decide) (by decide) h.1.2.2⟩,
        keepPair fr (by decide) (by decide) h.2.1⟩
    have s5 : FragW (qbin .mul 106 rowValue rowValue) WR P4 P5 T X := by
      refine qbinW .mul 106 90 90 _ _ cap qW pW pW (fun _ h => ⟨h.1.1.literals, h.2, h.2⟩) ?_
      intro a b h fr out
      exact ⟨keepI h.1 (by decide) fr (by decide) (by decide) (by decide) (by decide),
        by simpa [g, pow_two, Rational.Kind.value] using out⟩
    have s6 : FragW (qbin .add 110 110 106) WR P5 (I (i.val + 1) (i.val + 1)) T X := by
      refine qbinW .add 110 110 106 _ _ cap qW
        (ratio_len_prefix_width B z i.val i.isLt.le wb wz)
        (MV.width_mono (ratio_g_width B z i wb wz) termS)
        (fun _ h => ⟨h.1.1.literals, h.1.2.2, h.2⟩) ?_
      intro a b h fr out
      exact ⟨keepK h.1.1 (by decide) fr, keepPair fr (by decide) (by decide) h.1.2.1, qsum_next g i ▸ out⟩
    exact s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (FragW.skip WR _ T X))))))
  have lp := FragW.times 100 101 rows row m T X (fun j => I j j) WR (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (fun _ _ _ fr h => keepI h (by decide) fr (by decide) (by decide) (by decide) (by decide))
    cap (max_le oneX ((Nat.size_le_size mT).trans addrW)) each
  have ini : FragW (Layered.block (qset metric 0 ++ qset 110 0)) D K
      (fun v => I 0 0 v ∧ v rows.val = (m : ℤ) ∧ v 44 = 0 ∧ v 45 = 1) T X := by
    apply FragW.block
    · intro w hT hX _ _
      have hi := cap.trans hT
      have w1 : bits (1 : ℤ) ≤ (w.env 0).width := (by decide : bits (1 : ℤ) = 1) ▸ (oneX.trans hX)
      simp [qset, metric, safeBlock, safeOp, Named.Op.lower, bank, Op.instruction, memoryAddresses, operands,
        show bits (0 : ℤ) ≤ _ from Nat.zero_le _, w1] <;> omega
    · intro u h
      have fr : SameOutside D u (evalBlock (qset metric 0 ++ qset 110 0) u) :=
        evalBlock_frame (by simp [qset, metric, D, locals, writesIn, Named.Op.lower, bank, Op.writeAddress])
      have h' := keepK h (by rfl) fr
      refine ⟨fr, ⟨h', ?_, ?_⟩, h'.matrix.height, h'.literals.1, h'.literals.2.1⟩
      all_goals constructor <;> simp [qset, metric, evalBlock, Named.Op.lower, bank, Op.eval, Finsupp.update_apply]
  have hd := ratio_dot_prefix_width B t z m le_rfl wb wt wz
  have hl := ratio_len_prefix_width B z m le_rfl wb wz
  have f1 : FragW (qbin .add metric metric metric) D (I m m)
      (fun u => K u ∧ Rational.Pair u 108 (qsum f m + qsum f m) ∧ Rational.Pair u 110 (qsum g m)) T X := by
    refine qbinW .add 108 108 108 _ _ cap qW hd hd (fun _ h => ⟨h.1.literals, h.2.1, h.2.1⟩) ?_
    intro a b h fr out
    exact ⟨keepK h.1 (by decide) fr, out, keepPair fr (by decide) (by decide) h.2.2⟩
  have h2d : Rational.Width (qsum f m + qsum f m) (2 * S + 1) := by
    simpa only [two_mul] using MV.width_plus hd hd
  have f2 : FragW (qbin .div metric metric 110) D
      (fun u => K u ∧ Rational.Pair u 108 (qsum f m + qsum f m) ∧ Rational.Pair u 110 (qsum g m))
      (fun _ => True) T X :=
    qbinW .div 108 108 110 _ _ cap sumW h2d (MV.width_mono hl (by omega))
      (fun _ h => ⟨h.1.literals, h.2.1, h.2.2⟩) (fun _ _ _ _ _ => trivial)
  exact (ini.seq ((lp.retain (by decide : cursors 100 101 ∪ WR ⊆ D) (fun _ _ _ _ h => h)).seq
    (f1.seq (f2.seq (FragW.skip D _ T X))))).withSpec (fun u h => ratio_path B t z tr zr h th zh)

/-! ### `pointWidth` in an explicit window -/

theorem pointWidthW {m} (x : Point m) (src dst : R) (p T X : ℕ)
    (sh : 67 ≤ src.val) (dh : 67 ≤ dst.val) (ne : src.val ≠ dst.val) (dim : dst.val ≠ rows.val)
    (cap : 257 ≤ T) (mT : m ≤ T) (room : p = 0 ∧ x = 0 ∨ 257 < p ∧ p + 2 * m ≤ T)
    (addrW : T.size ≤ X) (wX : max 2 (pwidth x) ≤ X) :
    FragW (pointWidth src dst) (insert dst.val (locals 67))
      (fun u => Literals u ∧ u rows.val = (m : ℤ) ∧ u src.val = (p : ℤ) ∧ PointAt u p x)
      (fun u => u dst.val = (pwidth x : ℤ)) T X := by
  let D := insert dst.val (locals 67)
  let W := insert dst.val digitWrites
  let term (i : Fin m) : ℕ := (x i).num.natAbs.size + (x i).den.size + 1
  let psum (k : ℕ) : ℕ := 1 + ∑ i ∈ LLL.range m k, term i
  let I (k : ℕ) (a : Memory) := Literals a ∧ a src.val = (p : ℤ) ∧ PointAt a p x ∧ a dst.val = (psum k : ℤ)
  have dl := dst.isLt
  have sl := src.isLt
  have srcD : src.val ∉ D := by simp [D, ne, outside_reg src sh]
  have dstW : dst.val ∉ digitWrites := by
    simp [digitWrites, pairWrites, integerScratch, locals, show ctl = 256 from rfl]; omega
  have keepI {k a b} (h : I k a) {E : Finset ℕ} (e : E ⊆ D) (fr : SameOutside E a b) (nd : dst.val ∉ E) : I k b := by
    have f := fr.mono e
    have bw : D ⊆ locals 256 := by intro i hi; simp [D, locals] at hi ⊢; omega
    exact ⟨local_literals (f.mono bw) h.1, (f _ srcD).trans h.2.1, h.2.2.1.keep (by decide : 256 ≤ 257) (f.mono bw),
      (fr _ nd).trans h.2.2.2⟩
  have psum_le {k : ℕ} (hk : k ≤ m) : psum k ≤ pwidth x := by
    unfold psum pwidth term
    have sub : LLL.range m k ⊆ Finset.univ := Finset.subset_univ _
    have h := Finset.sum_le_sum_of_subset (f := fun i : Fin m => (x i).num.natAbs.size + (x i).den.size + 1) sub
    omega
  have twoX : 2 ≤ X := (le_max_left ..).trans wX
  have pxX : pwidth x ≤ X := (le_max_right ..).trans wX
  have step (i : Fin m) : FragW (seqs [getQ 63 src 61, bitLength 63 65, bitLength 64 66,
      Layered.block [.add dst dst 65, .add dst dst 66, inc dst]]) W
      (fun u => I i.val u ∧ u 61 = (i.val : ℤ) ∧ u 62 = ((m - i.val : ℕ) : ℤ) ∧ u 45 = 1) (I (i.val + 1)) T X := by
    let P0 (u : Memory) := I i.val u ∧ u 61 = (i.val : ℤ) ∧ u 62 = ((m - i.val : ℕ) : ℤ) ∧ u 45 = 1
    let P1 (u : Memory) := I i.val u ∧ Rational.Pair u 63 (x i)
    let P2 (u : Memory) := P1 u ∧ u 65 = ((x i).num.natAbs.size : ℤ)
    let P3 (u : Memory) := P2 u ∧ u 66 = ((x i).den.size : ℤ)
    have xiW : Rational.Width (x i) X := MV.width_mono (MV.point_word x i le_rfl) pxX
    have s1 : FragW (getQ 63 src 61) W P0 P1 T X := by
      apply (getQW 63 src 61 p i.val T X (x i) (by decide) (by decide) (by omega) cap
        (room.imp And.left (fun h => by have := i.isLt; omega)) addrW xiW (by omega) P0
        (fun _ h => h.1.2.1) (fun _ h => h.2.1) (fun _ h => h.1.1.2.1)
        (fun _ h => h.1.2.2.1.cell i)).retain
        (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      intro a b h fr out
      exact ⟨keepI h.1 (by intro y hy; simp [D, pairWrites, locals] at hy ⊢; omega) fr
        (by simp [pairWrites, locals, show ctl = 256 from rfl]; omega), out⟩
    have s2 : FragW (bitLength 63 65) W P1 P2 T X := by
      apply ((FragW.ofIn (UniformPrepared.bitLengthIn 63 65 (x i).num) cap (max_le twoX xiW.num)).weaken
        (P' := P1) (fun _ h => ⟨h.1.1, h.2.num⟩) (fun _ => id)).retain
        (by intro y hy; simp [W, digitWrites, integerScratch] at hy ⊢; omega)
      intro a b h fr out
      exact ⟨⟨keepI h.1 (by intro y hy; simp [D, integerScratch, locals] at hy ⊢; omega) fr
        (by simp [integerScratch, show ctl = 256 from rfl]; omega), keepPair fr (by decide) (by decide) h.2⟩, out⟩
    have s3 : FragW (bitLength 64 66) W P2 P3 T X := by
      apply ((FragW.ofIn (UniformPrepared.bitLengthIn 64 66 ((x i).den : ℤ)) cap (max_le twoX xiW.den)).weaken
        (P' := P2) (fun _ h => ⟨h.1.1.1, h.1.2.den⟩) (fun _ => id)).retain
        (by intro y hy; simp [W, digitWrites, integerScratch] at hy ⊢; omega)
      intro a b h fr out
      exact ⟨⟨⟨keepI h.1.1 (by intro y hy; simp [D, integerScratch, locals] at hy ⊢; omega) fr
        (by simp [integerScratch, show ctl = 256 from rfl]; omega), keepPair fr (by decide) (by decide) h.1.2⟩,
        (fr 65 (by decide)).trans h.2⟩, by simpa [addressBits, bits, FasterSVP.RAM.bits] using out⟩
    have s4 : FragW (Layered.block [.add dst dst 65, .add dst dst 66, inc dst]) W P3 (I (i.val + 1)) T X := by
      have hnext : psum (i.val + 1) = psum i.val + term i := by
        unfold psum
        rw [LLL.range_succ, Finset.sum_insert (by simp [LLL.range])]
        omega
      have wide : (psum (i.val + 1)).size ≤ X := (size_le_self _).trans ((psum_le i.isLt).trans pxX)
      apply ((addWidthsW dst (psum i.val)
        [(65, (x i).num.natAbs.size), (66, (x i).den.size), (MV.one, 1)] T X cap
        (by simpa [hnext, term, Nat.add_assoc] using wide)
        (by simp [List.forall_mem_cons, MV.one]; omega)).weaken (P' := P3)
        (fun _ h => ⟨h.1.1.1.2.2.2, by simpa [List.forall_mem_cons, MV.one] using
          (And.intro h.1.2 (And.intro h.2 h.1.1.1.1.2.1))⟩) (fun _ => id)).retain (by simp [W])
      intro _ _ h fr out
      have bw : ({dst.val} : Finset ℕ) ⊆ locals 256 := by simp [locals, show ctl = 256 from rfl]; omega
      exact ⟨local_literals (fr.mono bw) h.1.1.1.1, (fr _ (by simp; omega)).trans h.1.1.1.2.1,
        h.1.1.1.2.2.1.keep (by decide : 256 ≤ 257) (fr.mono bw),
        by simpa [hnext, term, Nat.add_assoc] using out⟩
    exact s1.seq (s2.seq (s3.seq (s4.seq (FragW.skip W _ T X))))
  have lp := FragW.times 61 62 rows _ m T X I W (by decide) (by decide) (by decide) (by decide)
    (by simp [W, digitWrites, pairWrites, integerScratch, locals, show ctl = 256 from rfl]; omega)
    (by simp [W, digitWrites, pairWrites, integerScratch, locals, show ctl = 256 from rfl]; omega)
    (by simp [W, digitWrites, pairWrites, integerScratch, locals, show ctl = 256 from rfl]; omega)
    (fun _ _ _ fr h => keepI h (by intro y hy; simp [D, cursors, locals] at hy ⊢; omega) fr
      (by simp [cursors, show ctl = 256 from rfl]; omega))
    cap (max_le (by omega) ((Nat.size_le_size mT).trans addrW)) step
  have ini : FragW (op (.const dst 1)) D
      (fun u => Literals u ∧ u rows.val = (m : ℤ) ∧ u src.val = (p : ℤ) ∧ PointAt u p x)
      (fun u => I 0 u ∧ u rows.val = (m : ℤ) ∧ u 44 = 0 ∧ u 45 = 1) T X := by
    apply (FragW.ofIn (constIn dst 1 T X cap (by change bits (1 : ℤ) ≤ X; have : bits (1 : ℤ) = 1 := rfl; omega) _) le_rfl le_rfl).retain
      (by simp [D])
    intro a b h fr out
    have bw : ({dst.val} : Finset ℕ) ⊆ locals 256 := by simp [locals, show ctl = 256 from rfl]; omega
    have l := local_literals (fr.mono bw) h.1
    exact ⟨⟨l, (fr _ (by simp; omega)).trans h.2.2.1, h.2.2.2.keep (by decide : 256 ≤ 257) (fr.mono bw),
      by simpa [psum] using out⟩, (fr _ (by simp; exact fun e => dim e.symm)).trans h.2.1, l.1, l.2.1⟩
  have path := ini.seq ((lp.retain (by
    intro y hy; simp [W, D, cursors, digitWrites, pairWrites, integerScratch, locals, show ctl = 256 from rfl] at hy ⊢; omega)
    (fun _ _ _ _ h => h)).seq (FragW.skip D _ T X))
  exact path.withSpec (fun u h => pointWidth_path x src dst p u sh dh ne dim h.1 h.2.1 h.2.2.1 h.2.2.2)

/-! ### `residualTo` in an explicit window -/

theorem residualW {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (p s tp zp dst T X W : ℕ)
    (layout : Below B p s tp zp dst) (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T) (endAt : dst + 2 * m ≤ T)
    (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (wb : width B ≤ W) (wt : pwidth t ≤ W) (wz : zwidth z ≤ W)
    (rowW : 2 * rowOperandLimit d W + 1 ≤ X) (resW : 2 * residualWidth d W + 1 ≤ X) :
    FragW (residualTo MV.residual Walk.originalT current) (residualRegs ∪ words dst (2 * m))
      (fun u => MetricInput B t z Walk.originalT current p s tp zp u ∧ u MV.residual.val = (dst : ℤ))
      (fun v => PointAt v dst (t + position B z)) T X := by
  let D := residualRegs ∪ words dst (2 * m)
  let WR := rowTemps ∪ words dst (2 * m)
  let P (u : Memory) := MetricInput B t z Walk.originalT current p s tp zp u ∧ u MV.residual.val = (dst : ℤ)
  have hp := layout.high
  have oneX : 1 ≤ X := by omega
  have wd : WR ⊆ D := Finset.union_subset_union ((Finset.erase_subset ..).trans (Finset.erase_subset ..)) (by rfl)
  have keep {a b} (h : P a) (fr : SameOutside D a b) : P b :=
    ⟨h.1.below layout (by decide) (by decide) fr,
      (fr _ (by simp [D, MV.residual, residualRegs, locals, words, show ctl = 256 from rfl]; omega)).trans h.2⟩
  let row := seqs [positionRow 100 current, getQ 102 Walk.originalT 100, qbin .add 104 102 rowValue, setQ MV.residual 100 104]
  have each (i : Fin m) : FragW row WR
      (fun u => P u ∧ u 100 = (i.val : ℤ) ∧ u 101 = ((m - i.val : ℕ) : ℤ) ∧ u 45 = 1) P T X := by
    have sW' := sW.resolve_left (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
    let P0 (u : Memory) := P u ∧ u 100 = (i.val : ℤ) ∧ u 101 = ((m - i.val : ℕ) : ℤ) ∧ u 45 = 1
    let P1 (u : Memory) := P u ∧ u 100 = (i.val : ℤ) ∧ Rational.Pair u 90 (position B z i)
    let P2 (u : Memory) := P u ∧ u 100 = (i.val : ℤ) ∧ Rational.Pair u 90 (position B z i) ∧ Rational.Pair u 102 (t i)
    let P3 (u : Memory) := P u ∧ u 100 = (i.val : ℤ) ∧ Rational.Pair u 104 (t i + position B z i)
    have s1 : FragW (positionRow 100 current) WR P0 P1 T X := by
      apply ((positionRowW B z i p s zp T X W 100 current (by decide) (by decide) cap mT dT
        (fun j => by have := layout.basis i j; omega) (Or.inr (by have := layout.z; omega))
        addrW sW' wb wz rowW).weaken (P' := P0)
        (fun u h => ⟨h.1.1.matrix, h.1.1.vector, h.1.1.vectorPtr, h.2.1, h.1.1.literals⟩) (fun _ => id)).retain
        ((by decide : locals 100 ⊆ rowTemps).trans Finset.subset_union_left)
      intro a b h fr out
      exact ⟨keep h.1 (fr.mono ((by decide : locals 100 ⊆ residualRegs).trans Finset.subset_union_left)),
        (fr 100 (by decide)).trans h.2.1, out⟩
    have tiW : Rational.Width (t i) X := MV.width_mono (MV.point_word t i wt) (by unfold residualWidth at resW; omega)
    have s2 : FragW (getQ 102 Walk.originalT 100) WR P1 P2 T X := by
      have room : tp + 2 * i.val + 2 ≤ T := by have := layout.target; have := i.isLt; omega
      apply (getQW 102 Walk.originalT 100 tp i.val T X (t i) (by decide) (by decide) (by decide) cap
        (Or.inr room) addrW tiW oneX P1 (fun _ h => h.1.1.pointPtr) (fun _ h => h.2.1)
        (fun _ h => h.1.1.literals.2.1) (fun _ h => h.1.1.point.cell i)).retain
        ((by decide : pairWrites 102 ⊆ rowTemps).trans Finset.subset_union_left)
      intro a b h fr out
      exact ⟨keep h.1 (fr.mono ((by decide : pairWrites 102 ⊆ residualRegs).trans Finset.subset_union_left)),
        (fr 100 (by decide)).trans h.2.1, keepPair fr (by decide) (by decide) h.2.2, out⟩
    have s3 : FragW (qbin .add 104 102 rowValue) WR P2 P3 T X := by
      have wt' : Rational.Width (t i) (residualWidth d W) := MV.width_mono (MV.point_word t i wt) (by unfold residualWidth; omega)
      have wp' : Rational.Width (position B z i) (residualWidth d W) :=
        MV.width_mono (MV.position_width B z i wb wz) (by unfold residualWidth; omega)
      refine qbinW .add 104 102 90 _ _ cap resW wt' wp' (fun _ h => ⟨h.1.1.literals, h.2.2.2, h.2.2.1⟩) ?_
        (sub := (by decide : insert 104 (insert 105 (locals 44)) ⊆ rowTemps).trans Finset.subset_union_left)
      intro a b h fr out
      exact ⟨keep h.1 (fr.mono ((by decide : insert 104 (insert 105 (locals 44)) ⊆ residualRegs).trans Finset.subset_union_left)),
        (fr 100 (by decide)).trans h.2.1, out⟩
    have s4 : FragW (setQ MV.residual 100 104) WR P3 P T X := by
      let q := t i + position B z i
      have qw : Rational.Width q X := MV.width_mono (MV.residual_word B z t i wb wz wt) (by omega)
      have sub : ({48, 49, dst + 2 * i.val, dst + 2 * i.val + 1} : Finset ℕ) ⊆ WR := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (by decide)
        · exact Finset.mem_union_left _ (by decide)
        all_goals apply Finset.mem_union_right; simp only [words, Finset.mem_Ico]; have := i.isLt; omega
      have core : FragW (setQ MV.residual 100 104) {48, 49, dst + 2 * i.val, dst + 2 * i.val + 1} P3 (fun _ => True) T X := by
        apply FragW.ofRunsSpec
        · apply RunsW.block
          intro w hT hX u h
          have hi := cap.trans hT
          have rd (k : ℕ) (le : k ≤ T) : bits (k : ℤ) ≤ (w.env 0).width := word_le addrW hX le
          have rdz {v : ℤ} (h0 : 0 ≤ v) (h1 : v ≤ T) := int_word addrW hX h0 h1
          have dp : u 170 = (dst : ℤ) := h.1.2
          have ix : u 100 = (i.val : ℤ) := h.2.1
          have qn : u 104 = q.num := h.2.2.num
          have qd : u 105 = (q.den : ℤ) := h.2.2.den
          have o1 : u 45 = 1 := h.1.1.literals.2.1
          have ep : ((dst : ℤ) + (i.val + i.val)).toNat = dst + 2 * i.val := by omega
          have ep1 : ((dst : ℤ) + (i.val + i.val) + 1).toNat = dst + 2 * i.val + 1 := by omega
          have n49 : dst + 2 * i.val ≠ 49 := by omega
          have n45 : dst + 2 * i.val ≠ 45 := by omega
          have n105 : dst + 2 * i.val ≠ 105 := by omega
          have ilt := i.isLt
          simp [qwrite, MV.residual, aux, addr, MV.one, safeBlock, safeOp, Named.Op.lower, bank, Op.eval,
            Op.instruction, memoryAddresses, operands, Finsupp.update_apply, dp, ix, qn, qd, o1, ep, ep1,
            n49, n45, n105, n49.symm, n45.symm, n105.symm, qw.num.trans hX,
            show addressBits q.den ≤ _ from qw.den.trans hX]
          all_goals repeat' apply And.intro
          all_goals first | omega | exact rd _ (by omega) | (apply rdz <;> push_cast <;> omega)
        · intro u h
          obtain ⟨v, path, frame, _⟩ := setQ_path MV.residual 100 104 dst i.val q u hp
            (by decide) (by decide) (by decide) h.1.2 h.2.1 h.2.2 h.1.1.literals.2.1
          exact ⟨v, path, frame, trivial⟩
      exact core.retain sub (fun _ _ h fr _ => keep h.1 ((fr.mono sub).mono wd))
    exact s1.seq (s2.seq (s3.seq (s4.seq (FragW.skip WR _ T X))))
  have free (j : ℕ) (key : j = 100 ∨ j = 101 ∨ j = 45) : j ∉ WR := by
    rcases key with rfl | rfl | rfl <;> simp [WR, rowTemps, residualRegs, locals, words, show ctl = 256 from rfl] <;> omega
  have ctr : cursors 100 101 ⊆ D := (show cursors 100 101 ⊆ residualRegs by decide).trans Finset.subset_union_left
  have lp := FragW.times 100 101 rows row m T X (fun _ => P) WR (by decide) (by decide) (by decide) (by decide)
    (free _ (by simp)) (free _ (by simp)) (free _ (by simp)) (fun _ _ _ fr h => keep h (fr.mono ctr))
    cap (max_le oneX ((Nat.size_le_size mT).trans addrW)) each
  exact ((lp.retain (Finset.union_subset ctr wd) (fun _ _ _ _ _ => trivial)).weaken
    (P' := P) (fun _ h => ⟨h, h.1.matrix.height, h.1.literals.1, h.1.literals.2.1⟩) (fun _ => id)).withSpec
    (fun u h => residual_path h.1 MV.residual h.2 (by decide) (by decide) (by decide) layout)

/-! ### Vector writes in an explicit window -/

private theorem writeCell_subset {d : ℕ} (p : ℕ) (i : Fin d) :
    ({48, p + i.val} : Finset ℕ) ⊆ insert (p + i.val) vecBodyTemps := by
  intro a h
  rcases Finset.mem_insert.mp h with rfl | h
  · exact Finset.mem_insert_of_mem (by decide : 48 ∈ vecBodyTemps)
  · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp h))

private theorem vectorWriterRuns {d T X : ℕ} (p : ℕ) (body : Text) (P : Memory → Prop)
    (hi : 257 < p) (cap : 257 ≤ T) (endAt : p + d ≤ T) (addrW : T.size ≤ X)
    (init : ∀ a, P a → a rank.val = (d : ℤ) ∧ Literals a)
    (row : ∀ i : Fin d, FragW body (insert (p + i.val) vecBodyTemps)
      (fun a => PrefixFrame P (vecTemps ∪ words p i.val) a ∧ a 116 = (i.val : ℤ)) (fun _ => True) T X) :
    RunsW (times 116 117 rank body) P T X := by
  let W := vecBodyTemps ∪ words p d
  let I (k : ℕ) := PrefixFrame P (vecTemps ∪ words p k)
  have free (k : ℕ) (h : k = 116 ∨ k = 117 ∨ k = 45) : k ∉ W := by
    rcases h with rfl | rfl | rfl <;> simp [W, vecBodyTemps, vecTemps, locals, words, show ctl = 256 from rfl] <;> omega
  have tmp : vecBodyTemps ⊆ vecTemps := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have ctr : cursors 116 117 ⊆ vecTemps := by decide
  have step (i : Fin d) : FragW body W
      (fun a => I i.val a ∧ a 116 = (i.val : ℤ) ∧ a 117 = ((d - i.val : ℕ) : ℤ) ∧ a 45 = 1)
      (I (i.val + 1)) T X := by
    have sub : insert (p + i.val) vecBodyTemps ⊆ W :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (by simp [words, i.isLt]), Finset.subset_union_left⟩
    apply ((row i).weaken (fun _ h => ⟨h.1, h.2.1⟩) (fun _ => id)).retain sub
    rintro a b ⟨⟨u, hu, old⟩, _⟩ fr _
    have grow : words p i.val ⊆ words p (i.val + 1) := Finset.Ico_subset_Ico le_rfl (by omega)
    have write : insert (p + i.val) vecBodyTemps ⊆ vecTemps ∪ words p (i.val + 1) :=
      Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ (by simp [words]), tmp.trans Finset.subset_union_left⟩
    exact ⟨u, hu, (old.mono (Finset.union_subset_union (by rfl) grow)).trans (fr.mono write)⟩
  have lp := FragW.times 116 117 rank body d T X I W (by decide) (by decide) (by decide) (by decide)
    (free _ (by simp)) (free _ (by simp)) (free _ (by simp))
    (fun _ _ _ fr ⟨u, hu, old⟩ => ⟨u, hu, old.trans (fr.mono (ctr.trans Finset.subset_union_left))⟩)
    cap (max_le ((Nat.size_le_size (by omega : 1 ≤ T)).trans addrW)
      ((Nat.size_le_size (by omega : d ≤ T)).trans addrW)) step
  exact lp.runs.weaken (fun a h =>
    ⟨⟨a, h, SameOutside.refl _ _⟩, (init a h).1, (init a h).2.1, (init a h).2.2.1⟩)

private theorem readPrefixW {d T X : ℕ} (out src : R) (dp sp : ℕ) (z : Coeff d) (i : Fin d)
    (P : Memory → Prop) (hi : 257 < dp) (sh : 120 ≤ src.val) (safe : ReadableDuring sp dp d)
    (cap : 257 ≤ T) (room : sp = 0 ∨ sp + d ≤ T) (addrW : T.size ≤ X) (zw : bits (z i) ≤ X)
    (ptr : ∀ a, P a → a src.val = (sp : ℤ)) (vec : ∀ a, P a → CoeffAt a sp z) :
    FragW (getZ out src 116) (insert out.val (locals 50))
      (fun a => PrefixFrame P (vecTemps ∪ words dp i.val) a ∧ a 116 = (i.val : ℤ)) (fun a => a out.val = z i) T X := by
  by_cases atCell : sp = 0 ∨ 257 < sp ∧ sp + i.val < T
  · refine (FragW.ofIn (UniformPrepared.getZIn out src 116 sp i.val T X (z i) cap atCell addrW zw)
      le_rfl le_rfl).weaken ?_ (fun _ => id)
    rintro a ⟨⟨u, hu, fr⟩, ix⟩
    exact ⟨(outside_cursor hi fr src sh).trans (ptr u hu), ix, source_digit (vec u hu) fr i (safe i)⟩
  · apply FragW.vacuous
    rintro a ⟨⟨u, hu, _⟩, _⟩
    exact atCell ((vec u hu).imp And.left (fun h =>
      ⟨h.1, by have := room.resolve_left (by omega); have := i.isLt; omega⟩))

private theorem blendW (mode : Blend) (sc : R) (x y s : ℤ) (T X : ℕ) (cap : 257 ≤ T)
    (sh : 120 ≤ sc.val) (xW : bits x ≤ X) (yW : bits y ≤ X)
    (mulW : mode = .subtract → bits s ≤ X ∧ bits (y * s) ≤ X) :
    FragW (mode.code sc) {118, 119} (fun a => a 118 = x ∧ a 119 = y ∧ a sc.val = s)
      (fun b => b 118 = mode.value x y s) T X := by
  refine RunsW.withFragment ?_ (UniformVEnum.blendU mode sc x y s)
  cases mode with
  | add =>
    intro w hT hX a h
    refine ⟨_, _, Steps.atom _ (by simp [Named.Op.lower]) ?_⟩
    simp [safeOp, Named.Op.lower, bank, Op.instruction, memoryAddresses, operands, h.1, h.2.1,
      xW.trans hX, yW.trans hX] <;> omega
  | subtract =>
    apply RunsW.block
    intro w hT hX a h
    have scHi := sc.isLt.trans (cap.trans hT)
    have ne : sc.val ≠ 119 := by omega
    obtain ⟨sw, prod⟩ := mulW rfl
    simp [safeBlock, safeOp, Named.Op.lower, bank, Op.eval, Op.instruction, memoryAddresses, operands,
      Finsupp.update_apply, ne, h.1, h.2.1, h.2.2, scHi, xW.trans hX, yW.trans hX, sw.trans hX, prod.trans hX]
    all_goals omega

private theorem blendRowW {d} (mode : Blend) (dst x y sc : R) (dp xp yp T X : ℕ)
    (v z : Coeff d) (s : ℤ) (i : Fin d) (hi : 257 < dp) (dh : 120 ≤ dst.val)
    (xh : 120 ≤ x.val) (yh : 120 ≤ y.val) (sh : 120 ≤ sc.val)
    (sx : ReadableDuring xp dp d) (sy : ReadableDuring yp dp d)
    (cap : 257 ≤ T) (dpT : dp + d ≤ T) (xpT : xp = 0 ∨ xp + d ≤ T) (ypT : yp = 0 ∨ yp + d ≤ T)
    (addrW : T.size ≤ X) (vW : bits (v i) ≤ X) (zW : bits (z i) ≤ X)
    (outW : bits (mode.value (v i) (z i) s) ≤ X)
    (mulW : mode = .subtract → bits s ≤ X ∧ bits (z i * s) ≤ X) :
    FragW (UniformVEnum.vectorRow mode dst x y sc) (insert (dp + i.val) vecBodyTemps)
      (fun a => PrefixFrame (VecInput dst x y sc dp xp yp v z s) (vecTemps ∪ words dp i.val) a ∧ a 116 = (i.val : ℤ))
      (fun _ => True) T X := by
  refine RunsW.withFragment ?_ (UniformVEnum.blendRow mode dst x y sc dp xp yp v z s i hi dh xh yh sh sx sy)
  intro w hT hX a ⟨⟨u, hu, old⟩, ix⟩
  let P := VecInput dst x y sc dp xp yp v z s
  have sub : vecBodyTemps ⊆ vecTemps ∪ words dp i.val :=
    ((Finset.erase_subset ..).trans (Finset.erase_subset ..)).trans Finset.subset_union_left
  have fromStart {b} (ab : SameOutside vecBodyTemps a b) := old.trans (ab.mono sub)
  obtain ⟨b, _, rx, ab, readX⟩ := readPrefixW 118 x dp xp v i P hi xh sx cap xpT addrW vW
    (fun _ h => h.left) (fun _ h => h.aVec) w hT hX a ⟨⟨u, hu, old⟩, ix⟩
  have ab' := ab.mono (by decide : insert 118 (locals 50) ⊆ vecBodyTemps)
  obtain ⟨c, _, ry, bc, readY⟩ := readPrefixW 119 y dp yp z i P hi yh sy cap ypT addrW zW
    (fun _ h => h.right) (fun _ h => h.bVec) w hT hX b ⟨⟨u, hu, fromStart ab'⟩, (ab 116 (by decide)).trans ix⟩
  have ac := ab'.trans (bc.mono (by decide : insert 119 (locals 50) ⊆ vecBodyTemps))
  obtain ⟨e, _, op', ce, value⟩ := blendW mode sc (v i) (z i) s T X cap sh vW zW mulW w hT hX c
    ⟨(bc 118 (by decide)).trans readX, readY, (outside_cursor hi (fromStart ac) sc sh).trans hu.factor⟩
  have ae := ac.trans (ce.mono (by decide : ({118, 119} : Finset ℕ) ⊆ vecBodyTemps))
  obtain ⟨b', _, write, _⟩ := UniformPrepared.setZIn dst 116 118 dp i.val T X _ cap
    (by have := i.isLt; omega) addrW outW (by decide) w ⟨hT, hX⟩ e
    ⟨(outside_cursor hi (fromStart ae) dst dh).trans hu.dest, (ae 116 (by decide)).trans ix, value⟩
  exact ⟨b', _, rx.seq (ry.seq (op'.seq (write.seq (Steps.skip w b'))))⟩

theorem fillZeroW (dst : R) (p d T X : ℕ) (hi : 257 < p) (dh : 120 ≤ dst.val)
    (cap : 257 ≤ T) (endAt : p + d ≤ T) (addrW : T.size ≤ X) :
    FragW (fillZero dst) (vecTemps ∪ words p d)
      (fun a => a dst.val = (p : ℤ) ∧ a rank.val = (d : ℤ) ∧ Literals a)
      (fun v => CoeffAt v p (0 : Coeff d)) T X := by
  refine (vectorWriterRuns p _ _ hi cap endAt addrW (fun _ h => h.2) ?_).withFragment
    (UniformVEnum.fillZeroU dst p d hi dh)
  intro i
  apply ((FragW.ofIn (UniformPrepared.setZIn dst 116 zero p i.val T X 0 cap (by have := i.isLt; omega)
    addrW (Nat.zero_le X) (by decide)) le_rfl le_rfl).weaken (fun u h => by
      obtain ⟨v, hv, fr⟩ := h.1
      exact ⟨(outside_cursor hi fr dst dh).trans hv.1, h.2, (vector_literals hi fr hv.2.2).1⟩)
    (fun _ _ => trivial)).retain (writeCell_subset p i) (fun _ _ _ _ _ => trivial)

theorem subScaledW {d} (dst y sc : R) (dp yp T X : ℕ) (v z : Coeff d) (s : ℕ)
    (hi : 257 < dp) (dh : 120 ≤ dst.val) (yh : 120 ≤ y.val) (sh : 120 ≤ sc.val)
    (sy : ReadableDuring yp dp d)
    (cap : 257 ≤ T) (dpT : dp + d ≤ T) (ypT : yp = 0 ∨ yp + d ≤ T) (addrW : T.size ≤ X)
    (vW : ∀ i, bits (v i) ≤ X) (zW : ∀ i, bits (z i) ≤ X) (sW : s.size ≤ X)
    (prodW : ∀ i, bits (z i * (s : ℤ)) ≤ X) (resW : ∀ i, bits (v i - z i * (s : ℤ)) ≤ X) :
    FragW (subScaled dst y sc) (vecTemps ∪ words dp d)
      (UniformVEnum.VecInput dst dst y sc dp dp yp v z (s : ℤ))
      (fun a => CoeffAt a dp (v - (s : ℤ) • z)) T X := by
  refine (vectorWriterRuns dp _ _ hi cap dpT addrW (fun _ h => ⟨h.dim, h.literals⟩) ?_).withFragment
    (UniformVEnum.subScaledU dst y sc dp yp v z s hi dh yh sh sy)
  intro i
  exact blendRowW .subtract dst dst y sc dp dp yp T X v z s i hi dh dh yh sh
    (ReadableDuring.self dp d) sy cap dpT (Or.inr dpT) ypT addrW (vW i) (zW i) (resW i)
    (fun _ => ⟨sW, prodW i⟩)

/-! ### `scoreCode` and `addZ` with explicit stride width (`sW`) -/

theorem scoreFlexW {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (tr zr : R) (p s tp zp T X L : ℕ)
    (th : 110 ≤ tr.val) (zh : 110 ≤ zr.val)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T)
    (cells : ∀ (i : Fin m) (j : Fin d), p + i.val * s + 2 * j.val + 2 ≤ T)
    (vecRoom : zp = 0 ∨ zp + d ≤ T) (troom : tp = 0 ∨ tp + 2 * m ≤ T)
    (addrW : T.size ≤ X) (sW : m = 0 ∨ d = 0 ∨ s.size ≤ X)
    (wb : width B ≤ L) (wz : zwidth z ≤ L) (wt : pwidth t ≤ L)
    (numW : UniformPrepared.originWords m d L ≤ X) :
    FragW (scoreCode tr zr) (locals 110) (MetricInput B t z tr zr p s tp zp)
      (fun u => Rational.Pair u 108 (C5.score B t z)) T X := by
  let K := scoreOperandLimit m d L
  let D := locals 110
  let W := (D.erase 100).erase 101
  let f (i : Fin m) := (t i + position B z i) ^ 2
  let Inv (i : ℕ) (a : Memory) := MetricInput B t z tr zr p s tp zp a ∧ Rational.Pair a 108 (qsum f i)
  have sub : W ⊆ D := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
  have keepM {a b : Memory} (h : MetricInput B t z tr zr p s tp zp a) {E : Finset ℕ} (e : E ⊆ D)
      (fr : SameOutside E a b) : MetricInput B t z tr zr p s tp zp b :=
    h.keep (by decide : 110 ≤ 160) th zh (fr.mono e)
  have stable (i : ℕ) {a b : Memory} (fr : SameOutside (cursors 100 101) a b) (h : Inv i a) : Inv i b :=
    ⟨keepM h.1 (by decide) fr, keepPair fr (by decide) (by decide) h.2⟩
  have rowK : 2 * rowOperandLimit d L + 1 ≤ X := (le_max_left ..).trans numW
  have scoreK : 2 * K + 1 ≤ X := (le_max_right ..).trans numW
  have roomK : 1 ≤ K ∧ rowWidth d L ≤ K ∧ 2 * rowWidth d L ≤ K ∧ L ≤ K ∧ residualWidth d L ≤ K ∧
      2 * residualWidth d L ≤ K ∧ scoreWidth m d L ≤ K := by
    dsimp only [K, scoreOperandLimit, residualWidth, scoreWidth]; omega
  have oneX : 1 ≤ X := by omega
  have LX : L ≤ X := by have := roomK.2.2.2.1; omega
  have step (i : Fin m) : FragW (seqs [positionRow 100 zr, getQ 102 tr 100, qbin .add 104 102 rowValue,
      qbin .mul 106 104 104, qbin .add metric metric 106]) W
      (fun u => Inv i.val u ∧ u 100 = (i.val : ℤ) ∧ u 101 = ((m - i.val : ℕ) : ℤ) ∧ u 45 = 1) (Inv (i.val + 1)) T X := by
    have sW' := sW.resolve_left (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
    let P1 (u : Memory) := Inv i.val u ∧ u 100 = (i.val : ℤ) ∧ Rational.Pair u 90 (position B z i)
    have s1 : FragW (positionRow 100 zr) W
        (fun u => Inv i.val u ∧ u 100 = (i.val : ℤ) ∧ u 101 = ((m - i.val : ℕ) : ℤ) ∧ u 45 = 1) P1 T X := by
      apply ((positionRowW B z i p s zp T X L 100 zr (by decide) (by omega) cap mT dT (cells i) vecRoom addrW sW'
        wb wz rowK).weaken (fun u h => ⟨h.1.1.matrix, h.1.1.vector, h.1.1.vectorPtr, h.2.1, h.1.1.literals⟩)
        (fun _ => id)).retain (by decide)
      intro a b h fr q
      exact ⟨⟨keepM h.1.1 (by decide) fr, keepPair fr (by decide) (by decide) h.1.2⟩, (fr 100 (by decide)).trans h.2.1, q⟩
    let P2 (u : Memory) := Inv i.val u ∧ Rational.Pair u 90 (position B z i) ∧ Rational.Pair u 102 (t i)
    have s2 : FragW (getQ 102 tr 100) W P1 P2 T X := by
      have cell := fun u (h : P1 u) => h.1.1.point.cell i
      have tW : Rational.Width (t i) X := MV.width_mono (point_word t i wt) LX
      apply (getQW 102 tr 100 tp i.val T X (t i) (by decide) (by decide) (by omega) cap
        (troom.imp id (fun h0 => by have := i.isLt; omega)) addrW tW oneX P1
        (fun _ h => h.1.1.pointPtr) (fun _ h => h.2.1) (fun _ h => h.1.1.literals.2.1) cell).retain (by decide)
      intro a b h fr q
      exact ⟨⟨keepM h.1.1 (by decide) fr, keepPair fr (by decide) (by decide) h.1.2⟩,
        keepPair fr (by decide) (by decide) h.2.2, q⟩
    have word := MV.width_mono (position_width B z i wb wz) roomK.2.1
    have tK : Rational.Width (t i) K := MV.width_mono (point_word t i wt) roomK.2.2.2.1
    let P3 (u : Memory) := Inv i.val u ∧ Rational.Pair u 104 (t i + position B z i)
    have s3 : FragW (qbin .add 104 102 rowValue) W P2 P3 T X := by
      refine qbinW .add 104 102 rowValue _ _ cap scoreK tK word (fun _ h => ⟨h.1.1.literals, h.2.2, h.2.1⟩) ?_
      intro a b h fr q
      exact ⟨⟨keepM h.1.1 (by decide) fr, keepPair fr (by decide) (by decide) h.1.2⟩, q⟩
    have rW := MV.width_mono (residual_word B z t i wb wz wt) roomK.2.2.2.2.1
    let P4 (u : Memory) := Inv i.val u ∧ Rational.Pair u 106 (f i)
    have s4 : FragW (qbin .mul 106 104 104) W P3 P4 T X := by
      refine qbinW .mul 106 104 104 _ _ cap scoreK rW rW (fun _ h => ⟨h.1.1.literals, h.2, h.2⟩) ?_
      intro a b h fr q
      refine ⟨⟨keepM h.1.1 (by decide) fr, keepPair fr (by decide) (by decide) h.1.2⟩, ?_⟩
      have e : f i = (t i + position B z i) * (t i + position B z i) := pow_two _
      rw [e]; exact q
    have prefixW : Rational.Width (qsum f i.val) K :=
      MV.width_mono (score_prefix_width B z t i.val i.isLt.le wb wz wt) roomK.2.2.2.2.2.2
    have termW : Rational.Width (f i) K := by
      have := width_times (residual_word B z t i wb wz wt) (residual_word B z t i wb wz wt)
      exact MV.width_mono (by simpa only [f, pow_two] using this) (by have := roomK.2.2.2.2.2.1; omega)
    have s5 : FragW (qbin .add metric metric 106) W P4 (Inv (i.val + 1)) T X := by
      refine qbinW .add metric metric 106 _ _ cap scoreK prefixW termW (fun _ h => ⟨h.1.1.literals, h.1.2, h.2⟩) ?_
      intro a b h fr q
      refine ⟨keepM h.1.1 (by decide) fr, ?_⟩
      rw [qsum_next f i]; exact q
    exact s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (FragW.skip W _ T X)))))
  have lp := FragW.times 100 101 rows _ m T X Inv W (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) stable cap (max_le oneX ((Nat.size_le_size mT).trans addrW)) step
  have start : FragW (Layered.block (qset metric 0)) D (MetricInput B t z tr zr p s tp zp)
      (fun u => Inv 0 u ∧ u rows.val = (m : ℤ) ∧ u 44 = 0 ∧ u 45 = 1) T X := by
    intro w hT hX u h
    obtain ⟨_, keep, zq⟩ := zeroPair metric u (by decide)
    have fr := keep.mono (by decide : ({108, 109} : Finset ℕ) ⊆ D)
    have hu := keepM h (le_refl _) fr
    exact ⟨_, _, UniformPrepared.zeroPairSteps metric u (cap.trans hT) (oneX.trans hX), fr,
      ⟨hu, by simpa [metric] using zq⟩, hu.matrix.height, hu.literals.1, hu.literals.2.1⟩
  exact (start.seq ((lp.retain (by decide) (fun _ _ _ _ h => h)).seq (FragW.skip D _ T X))).withSpec
    (fun u h => score_path B t z tr zr h th zh)

theorem addZW {d} (dst x y : R) (dp xp yp T X : ℕ) (v z : Coeff d)
    (hi : 257 < dp) (dh : 120 ≤ dst.val) (xh : 120 ≤ x.val) (yh : 120 ≤ y.val)
    (sx : ReadableDuring xp dp d) (sy : ReadableDuring yp dp d)
    (cap : 257 ≤ T) (dpT : dp + d ≤ T) (xpT : xp = 0 ∨ xp + d ≤ T) (ypT : yp = 0 ∨ yp + d ≤ T)
    (addrW : T.size ≤ X)
    (vW : ∀ i, bits (v i) ≤ X) (zW : ∀ i, bits (z i) ≤ X) (sumW : ∀ i, bits (v i + z i) ≤ X) :
    FragW (addZ dst x y) (vecTemps ∪ words dp d)
      (UniformVEnum.VecInput dst x y rank dp xp yp v z (d : ℤ))
      (fun a => CoeffAt a dp (v + z)) T X := by
  refine (vectorWriterRuns dp _ _ hi cap dpT addrW (fun _ h => ⟨h.dim, h.literals⟩) ?_).withFragment
    (UniformVEnum.addZU dst x y dp xp yp v z hi dh xh yh sx sy)
  intro i
  exact blendRowW .add dst x y rank dp xp yp T X v z d i hi dh xh yh (by decide) sx sy
    cap dpT xpT ypT addrW (vW i) (zW i) (sumW i) (fun h => by cases h)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
