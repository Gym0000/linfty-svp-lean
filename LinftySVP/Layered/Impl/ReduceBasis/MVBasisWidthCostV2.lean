import LinftySVP.Layered.Impl.ReduceBasis.MVBasisWidth
import LinftySVP.Layered.Impl.ReduceBasis.SlidePaidMatrixMeter
import LinftySVP.Layered.Impl.ReduceBasis.MVWidthCostV2
import LinftySVP.Layered.Impl.ReduceBasis.MVSortMergeCostV2
import LinftySVP.Layered.Impl.ReduceBasis.MVWalkFace

/-! The basis width meter at its actual count for an arbitrary row pitch, as
used on the active prefix inside a parent matrix (`Face.dimensions_path` in
every layer child). `dense_width_count` only covers the dense pitch `2d`. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel
open Preprocessing
set_option maxRecDepth 12000

theorem cell_bits {m d} (B : Mat m d) (i : Fin m) (j : Fin d) :
    (B i j).num.natAbs.size+(B i j).den.size ≤ C5.width B := by
  let f (i : Fin m) (j : Fin d) := (FasterSVP.GDD26.encRat (B i j)).length
  have col := Finset.single_le_sum (s := Finset.univ) (f := f i) (fun k _ => Nat.zero_le _) (Finset.mem_univ j)
  have row := Finset.single_le_sum (s := Finset.univ) (f := fun r => ∑ c, f r c)
    (fun r _ => Nat.zero_le _) (Finset.mem_univ i)
  have all := MV.width_formula B
  change ((C5.width B : ℕ) : ℤ)=_+∑ r,∑ c, (f r c : ℤ) at all
  have whole : C5.width B=LLL.shape m d+∑ r,∑ c,f r c := by exact_mod_cast all
  have word : f i j=3+2*((B i j).num.natAbs.size+(B i j).den.size) := by simp [f,Encoding.encRat_length]; omega
  omega

theorem widthRow_count {m d} (B : Mat m d) (p s : ℕ) (i : Fin m) (v : Memory)
    (rep : BasisAt B p s v) (lit : Literals v) (ix : v 58=(i.val : ℤ)) :
    let body := seqs [basisCell 63 58 61,bitLength 63 65,bitLength 64 66,
      block [.add 65 65 66,.add 65 65 65,.add wb wb 65,.add wb wb 67]]
    ∃ u, Physical (times 61 62 rank body) v u ∧ SameOutside widthRowWrites v u ∧
      Executed.count (times 61 62 rank body) v ≤ 5+(5+(29+5*C5.width B))*d := by
  intro body
  let P (_ : ℕ) (a : Memory) := SameOutside widthRowWrites v a
  have ctr : cursors 61 62⊆widthRowWrites := Finset.subset_union_left
  have stable (j : ℕ) {a b : Memory} (f : SameOutside (cursors 61 62) a b) (h : P j a) : P j b := h.trans (f.mono ctr)
  have step (j : Fin d) (a : Memory) (h : P j.val a) (cj : a 61=(j.val : ℤ))
      (_ : a 62=((d-j.val : ℕ) : ℤ)) (_ : a 45=1) : ∃ b, Physical body a b ∧
        SameOutside widthCellWrites a b ∧ P (j.val+1) b ∧ Executed.count body a ≤ 29+5*C5.width B := by
    have old := h.mono (show widthRowWrites⊆locals 153 by decide)
    have src := rep.keep (by decide : 153≤160) old
    have la := local_literals old lit
    obtain ⟨b,read,fr,q⟩ := basisCell_path 63 58 61 a p s i.val j.val (B i j) (by decide) (by decide)
      (by decide) rep.above src.first src.pitch ((h _ (by decide)).trans ix) cj la.2.1 (src.cell i j)
    have lb := local_literals (fr.mono (by decide : pairWrites 63⊆locals 67)) la
    obtain ⟨e,g,num,den,fs,_,_⟩ := digit_paths q lb
    obtain ⟨e',num',fr1,_⟩ := bitLength_path 63 65 b lb
    obtain rfl : e'=e := Physical.same num' num
    have litE := local_literals (fr1.mono (show insert (65 : ℕ) integerScratch⊆locals 67 by decide)) lb
    have cellC := Executed.straight_bound read (k := 7) (by rfl)
    have numC := Executed.paid (SlideMeasure.bitMeter 63 65 (B i j).num) (show Literals b ∧ b 63=(B i j).num from ⟨lb,q.num⟩)
    have denC := Executed.paid (SlideMeasure.bitMeter 64 66 ((B i j).den : ℤ))
      (show Literals e' ∧ e' 64=((B i j).den : ℤ) from ⟨litE,(fr1 64 (by decide)).trans q.den⟩)
    change Executed.count (bitLength 63 65) b ≤ 9+5*(B i j).num.natAbs.size at numC
    change Executed.count (bitLength 64 66) e' ≤ 9+5*((B i j).den : ℤ).natAbs.size at denC
    simp only [Int.natAbs_natCast] at denC
    have bits := cell_bits B i j
    have ag : SameOutside digitWrites a g := (fr.mono (by decide)).trans fs
    let os : Ops := [.add 65 65 66,.add 65 65 65,.add wb wb 65,.add wb wb 67]
    have add := Physical.blockRun os g (by simp [os,Named.Op.lower])
    have endF := evalBlock_frame (d := widthCellWrites) (ops := os) (m := g) (by
      simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress,wb,widthCellWrites,digitWrites])
    have done := (ag.mono (Finset.subset_insert ..)).trans endF
    have last := add.seq (Physical.skip _)
    have dl := den.seq last
    have ndl := num.seq dl
    have bound : Executed.count body a ≤ 29+5*C5.width B := by
      change Executed.count (.seq _ (.seq _ (.seq _ (.seq _ .skip)))) a ≤ _
      rw [Executed.seq read ndl,Executed.seq num dl,Executed.seq den last,Executed.seq add (Physical.skip _),Executed.skip,
        Executed.block os g (by simp [os,Named.Op.lower])]
      change _+(_+(_+(4+0))) ≤ _
      omega
    exact ⟨_,read.seq (num.seq (den.seq (add.seq (Physical.skip _)))),done,
      h.trans (done.mono Finset.subset_union_right),bound⟩
  obtain ⟨a,run,fr,_,upper⟩ := Executed.times_const_path (i := 61) (k := 62) (len := rank) (t := body) (P := P) (D := widthCellWrites)
    (29+5*C5.width B) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    stable step v (SameOutside.refl _ _) rep.columns lit.1 lit.2.1
  exact ⟨a,run,fr,upper⟩

theorem basisWidth_count {m d} (B : Mat m d) (p s : ℕ) (v : Memory) (rep : BasisAt B p s v) (lit : Literals v) :
    Executed.count basisWidth v ≤ 29+5*m.size+5*d.size+(10+(34+5*C5.width B)*d)*m := by
  let rowBody := times 61 62 rank (seqs [basisCell 63 58 61,bitLength 63 65,bitLength 64 66,
    block [.add 65 65 66,.add 65 65 65,.add wb wb 65,.add wb wb 67]])
  let P (_ : ℕ) (a : Memory) := SameOutside widthWrites v a
  have stable (k : ℕ) {a b : Memory} (fr : SameOutside (cursors 58 59) a b) (h : P k a) : P k b :=
    h.trans (fr.mono (by decide))
  have step (i : Fin m) (a : Memory) (h : P i.val a) (ix : a 58=(i.val : ℤ))
      (_ : a 59=((m-i.val : ℕ) : ℤ)) (_ : a 45=1) :
      ∃ b, Physical rowBody a b ∧ SameOutside widthRowWrites a b ∧ P (i.val+1) b ∧
        Executed.count rowBody a ≤ 5+(34+5*C5.width B)*d := by
    have old := h.mono (show widthWrites⊆locals 153 by decide)
    obtain ⟨b,run,fr,cost⟩ := widthRow_count B p s i a (rep.keep (by decide) old) (local_literals old lit) ix
    exact ⟨b,run,fr,h.trans (fr.mono (by decide : widthRowWrites⊆widthWrites)),by
      change _ ≤ 5+(5+(29+5*C5.width B))*d at cost; nlinarith [cost]⟩
  obtain ⟨a,bitsM,fa,_⟩ := bitLength_path rows 65 v lit
  have la := local_literals (fa.mono (show insert (65 : ℕ) integerScratch⊆locals 67 by decide)) lit
  obtain ⟨b,bitsD,fb,_⟩ := bitLength_path rank 66 a la
  have mC := Executed.paid (SlideMeasure.bitMeter rows 65 (m : ℤ)) (show Literals v ∧ v rows.val=(m : ℤ) from ⟨lit,rep.height⟩)
  have rankA := (fa rank.val (by decide)).trans rep.columns
  have dC := Executed.paid (SlideMeasure.bitMeter rank 66 (d : ℤ)) (show Literals a ∧ a rank.val=(d : ℤ) from ⟨la,rankA⟩)
  change Executed.count (bitLength rows 65) v ≤ 9+5*(m : ℤ).natAbs.size at mC
  change Executed.count (bitLength rank 66) a ≤ 9+5*(d : ℤ).natAbs.size at dC
  simp only [Int.natAbs_natCast] at mC dC
  let os : Ops := [.add wb 65 66,.add wb wb wb,.add wb wb rows,.add wb wb rank,.const 67 3,.add wb wb 67]
  let a₀ := evalBlock os b
  have initRun := Physical.blockRun os b (by simp [os,Named.Op.lower])
  have fc : SameOutside widthWrites b a₀ := evalBlock_frame (by
    simp [os,wb,widthWrites,locals,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have keep : SameOutside widthWrites v a₀ := ((fa.mono (by decide)).trans (fb.mono (by decide))).trans fc
  have l := local_literals (keep.mono (show widthWrites⊆locals 153 by decide)) lit
  obtain ⟨u,loop,_,_,upper⟩ := Executed.times_const_path (i := 58) (k := 59) (len := rows) (t := rowBody) (P := P) (D := widthRowWrites)
    (5+(34+5*C5.width B)*d) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    stable step a₀ keep ((keep rows.val (by decide)).trans rep.height) l.1 l.2.1
  have t3 := loop.seq (Physical.skip _)
  have t2 := initRun.seq t3
  have t1 := bitsD.seq t2
  change Executed.count (.seq (bitLength rows 65) (.seq (bitLength rank 66) (.seq (block os) (.seq (times 58 59 rows rowBody) .skip)))) v ≤ _
  rw [Executed.seq bitsM t1,Executed.seq bitsD t2,Executed.seq initRun t3,Executed.seq loop (Physical.skip _),Executed.skip,
    Executed.block os b (by simp [os,Named.Op.lower])]
  change _+(_+(6+(_+0))) ≤ _
  nlinarith [upper,mC,dC]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
