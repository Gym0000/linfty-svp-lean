import LinftySVP.Layered.Impl.ReduceBasis.MVPointWidth

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel FasterSVP.GDD26 Preprocessing
set_option maxRecDepth 12000

def cellBill (q : ℚ) : ℤ := (encRat q).length
def widthCellWrites : Finset ℕ := insert 152 digitWrites
def widthRowWrites := cursors 61 62 ∪ widthCellWrites
def widthWrites := insert 152 (locals 68)

private theorem widthRow {m d} (B : Mat m d) (p s : ℕ) (i : Fin m) (v : Memory)
    (rep : BasisAt B p s v) (lit : Literals v) (ix : v 58=(i.val : ℤ)) (c : ℤ)
    (sum0 : v 152=c) (three : v 67=3) :
    let body := seqs [basisCell 63 58 61,bitLength 63 65,bitLength 64 66,
      block [.add 65 65 66,.add 65 65 65,.add wb wb 65,.add wb wb 67]]
    ∃ u, Physical (times 61 62 rank body) v u ∧ SameOutside widthRowWrites v u ∧
      u 152=c+∑ j, cellBill (B i j) := by
  intro body
  let term := fun j => cellBill (B i j)
  let Inv (j : ℕ) (a : Memory) := SameOutside widthRowWrites v a ∧ a 152=c+LLL.prefSum term j
  have stable (j : ℕ) {a b : Memory} (f : SameOutside (cursors 61 62) a b) (h : Inv j a) : Inv j b :=
    ⟨h.1.trans (f.mono Finset.subset_union_left),(f _ (by decide)).trans h.2⟩
  have step (j : Fin d) (a : Memory) (h : Inv j.val a) (cj : a 61=(j.val : ℤ))
      (_ : a 62=((d-j.val : ℕ) : ℤ)) (_ : a 45=1) : ∃ b, Physical body a b ∧
        SameOutside widthCellWrites a b ∧ Inv (j.val+1) b := by
    have old := h.1.mono (show widthRowWrites⊆locals 153 by decide)
    have src := rep.keep (by decide : 153≤160) old
    have la := local_literals old lit
    obtain ⟨b,read,fr,q⟩ := basisCell_path 63 58 61 a p s i.val j.val (B i j) (by decide) (by decide)
      (by decide) rep.above src.first src.pitch ((h.1 _ (by decide)).trans ix) cj la.2.1 (src.cell i j)
    obtain ⟨e,g,num,den,fs,nx,dx⟩ := digit_paths q (local_literals (fr.mono (by decide : pairWrites 63⊆locals 67)) la)
    have ag : SameOutside digitWrites a g := (fr.mono (by decide)).trans fs
    have threeG := (ag 67 (by decide)).trans ((h.1 67 (by decide)).trans three)
    have value := (ag 152 (by decide)).trans h.2
    let os : Ops := [.add 65 65 66,.add 65 65 65,.add wb wb 65,.add wb wb 67]
    obtain ⟨add, endF⟩ := Physical.blockFrame os g widthCellWrites
    have done := (ag.mono (Finset.subset_insert ..)).trans endF
    refine ⟨_,read.seq (num.seq (den.seq (add.seq (Physical.skip _)))),done,
      h.1.trans (done.mono Finset.subset_union_right),?_⟩
    simp [os,wb,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,nx,dx,value,threeG,
      LLL.sum_step,term,cellBill,Encoding.encRat_length]
    ring
  obtain ⟨a,run,fr,ans⟩ := times_path 61 62 rank body d Inv widthCellWrites
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    stable step v ⟨SameOutside.refl _ _,by simpa using sum0⟩ rep.columns lit.1 lit.2.1
  exact ⟨a,run,fr,by simpa [term] using ans.2⟩

theorem width_formula {m d} (B : Mat m d) :
    ((C5.width B : ℕ) : ℤ)=(LLL.shape m d : ℤ)+∑ i,∑ j,cellBill (B i j) := by
  simp [C5.width,LLL.shape,cellBill,Encoding.size_eq_sum,encNat_length,← Nat.size_eq_bits_len]
  ring

theorem basisWidth_path {m d} (B : Mat m d) (p s : ℕ) (v : Memory) (rep : BasisAt B p s v) (lit : Literals v) :
    ∃ u, Physical basisWidth v u ∧ SameOutside widthWrites v u ∧ u wb.val=(C5.width B : ℤ) := by
  let term := fun i => ∑ j,cellBill (B i j)
  let Inv (k : ℕ) (a : Memory) := SameOutside widthWrites v a ∧ a 67=3 ∧
    a 152=(LLL.shape m d : ℤ)+LLL.prefSum term k
  have stable (k : ℕ) {a b : Memory} (fr : SameOutside (cursors 58 59) a b) (h : Inv k a) : Inv k b :=
    ⟨h.1.trans (fr.mono (by decide)),(fr _ (by decide)).trans h.2.1,(fr _ (by decide)).trans h.2.2⟩
  have step (i : Fin m) (a : Memory) (h : Inv i.val a) (ix : a 58=(i.val : ℤ))
      (_ : a 59=((m-i.val : ℕ) : ℤ)) (_ : a 45=1) :
      ∃ b, Physical (times 61 62 rank (seqs [basisCell 63 58 61,bitLength 63 65,bitLength 64 66,
        block [.add 65 65 66,.add 65 65 65,.add wb wb 65,.add wb wb 67]])) a b ∧
        SameOutside widthRowWrites a b ∧ Inv (i.val+1) b := by
    have old := h.1.mono (show widthWrites⊆locals 153 by decide)
    obtain ⟨b,run,fr,out⟩ := widthRow B p s i a (rep.keep (by decide) old) (local_literals old lit) ix _ h.2.2 h.2.1
    exact ⟨b,run,fr,h.1.trans (fr.mono (by decide : widthRowWrites⊆widthWrites)),
      (fr 67 (by decide)).trans h.2.1,by simpa [term,LLL.sum_step,add_assoc] using out⟩
  obtain ⟨a,bitsM,fa,mv⟩ := bitLength_path rows 65 v lit
  have la := local_literals (fa.mono (show insert (65 : ℕ) integerScratch⊆locals 67 by decide)) lit
  obtain ⟨b,bitsD,fb,dv⟩ := bitLength_path rank 66 a la
  have rowB : b 160=(m : ℤ) := (fb 160 (by decide)).trans ((fa 160 (by decide)).trans rep.height)
  have rankA := (fa rank.val (by decide)).trans rep.columns
  have rankB : b 161=(d : ℤ) := (fb 161 (by decide)).trans rankA
  have wm : b 65=(m.size : ℤ) := by
    change a 65=((v rows.val).natAbs.size : ℤ) at mv
    simpa [rep.height] using (fb 65 (by decide)).trans mv
  have wd : b 66=(d.size : ℤ) := by
    change b 66=((a rank.val).natAbs.size : ℤ) at dv
    simpa [rankA] using dv
  let os : Ops := [.add wb 65 66,.add wb wb wb,.add wb wb rows,.add wb wb rank,.const 67 3,.add wb wb 67]
  let a₀ := evalBlock os b
  obtain ⟨initRun, fc⟩ := Physical.blockFrame os b widthWrites
  have keep : SameOutside widthWrites v a₀ := ((fa.mono (by decide)).trans (fb.mono (by decide))).trans fc
  have init : Inv 0 a₀ := by
    refine ⟨keep,?_,?_⟩ <;>
      simp [a₀,os,wb,rows,rank,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,wm,wd,rowB,rankB,LLL.shape] <;> ring
  have l := local_literals (keep.mono (show widthWrites⊆locals 153 by decide)) lit
  obtain ⟨u,loop,_,endState⟩ := times_path 58 59 rows _ m Inv widthRowWrites
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    stable step a₀ init ((keep rows.val (by decide)).trans rep.height) l.1 l.2.1
  exact ⟨_,bitsM.seq (bitsD.seq (initRun.seq (loop.seq (Physical.skip _)))),endState.1,by simpa [wb,width_formula,term] using endState.2.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
