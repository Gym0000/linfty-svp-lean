import LinftySVP.Layered.Impl.ReduceBasis.UniformSupport
import LinftySVP.Layered.Impl.ReduceBasis.MVOriginScore
import LinftySVP.Layered.Impl.ReduceBasis.MVRationalBudgetV2

/-! Completion-independent budgets for the rational row kernels of the final
selection: zero pairs, coefficient reads, basis cells, row products and the
origin score. Every word read is fixed by the stated storage facts; the
width of each rational operand is chosen from its value before any memory. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPreparedScore
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps FasterSVP.GDD26
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

theorem vacuous {t : Text} {D : Finset ℕ} {P Q : Memory → Prop} (no : ∀ u, ¬P u) : Fragment t D P Q :=
  ⟨⟨0,0,0⟩,fun _ _ u h => (no u h).elim⟩

/-- A width bound for one rational, determined by its value. -/
def wq (x : ℚ) : ℕ := bits x.num + bits (x.den : ℤ)

theorem width_of (x : ℚ) {W : ℕ} (h : wq x ≤ W) : Rational.Width x W :=
  ⟨by unfold wq at h; omega,by unfold wq at h; omega⟩

theorem qbinU (k : Rational.Kind) (dst a b : R) (x y : ℚ)
    (ad : (a+1).val=a.val+1) (bd : (b+1).val=b.val+1) (dd : (dst+1).val=dst.val+1)
    (ah : 49<a.val) (bh : 49<b.val) (dh : 49<dst.val) :
    Fragment (MV.qbin k dst a b) (insert dst.val (insert (dst.val+1) (locals 44)))
      (fun m => Literals m ∧ Rational.Pair m a.val x ∧ Rational.Pair m b.val y)
      (fun u => Rational.Pair u dst.val (k.value x y)) :=
  SlideMemory.uniformPaid (qbin_uniform k dst a b x y (wq x+wq y)
    (width_of x (Nat.le_add_right ..)) (width_of y (Nat.le_add_left ..)) ad bd dd ah bh dh)

theorem pairZeroU (dst : R) (dn : (dst+1).val=dst.val+1) (P : Memory → Prop) :
    Fragment (block (qset dst 0)) {dst.val,dst.val+1} P (fun v => Rational.Pair v dst.val 0) := by
  apply Fragment.uniformBlock (det := by simp [qset,Named.Op.lower])
  · intro u v _ _
    simp [qset,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands]
  · intro u _
    obtain ⟨_,fr,q⟩ := MV.zeroPair dst u dn
    exact ⟨fr,q⟩

/-- A null-based rational read only writes the zero pair. -/
theorem getQNullU (dst base i : R) (P : Memory → Prop) (dn : (dst+1).val=dst.val+1) (dh : 49<dst.val)
    (bp : ∀ u, P u → u base.val=0) :
    Fragment (getQ dst base i) (pairWrites dst) P (fun v => Rational.Pair v dst.val 0) := by
  apply Fragment.no (x := 0) (by decide) bp (by simp [pairWrites,locals])
  · intro u h
    exact ⟨by simpa [Finsupp.update_apply,show ctl=256 from rfl,show dst.val≠256 by omega] using h.num,
      by simpa [Finsupp.update_apply,show ctl=256 from rfl,show dst.val+1≠256 by omega] using h.den⟩
  · apply SlideCount.retain (pairZeroU dst dn P) (by simp [pairWrites,Finset.insert_subset_iff])
    intro _ _ _ _ h; exact h

theorem getZU (dst base i : R) (P : Memory → Prop) (p j : ℕ) (x : ℤ)
    (bp : ∀ u, P u → u base.val=(p : ℤ)) (ix : ∀ u, P u → u i.val=(j : ℤ))
    (val : p=0 ∧ x=0 ∨ 257<p ∧ ∀ u, P u → u (p+j)=x) :
    Fragment (getZ dst base i) (insert dst.val (locals 50)) P (fun v => v dst.val=x) := by
  have ne : dst.val≠256 := by have := dst.isLt; omega
  rcases val with ⟨rfl,rfl⟩|⟨hp,vx⟩
  · apply Fragment.no (x := 0) (by decide) (fun u h => by simpa using bp u h) (by simp [locals])
    · intro u h; simpa [Finsupp.update_apply,show ctl=256 from rfl,ne] using h
    · exact SlideSwitch.literal _ dst 0 (Finset.mem_insert_self ..) P
  · have eq : ((p : ℤ)+j).toNat=p+j := by omega
    have overlap : p+j≠48 := by omega
    apply Fragment.yes (x := (p : ℤ)) (by omega) bp
    apply Fragment.uniformBlock (os := [.add addr base i,.load dst addr]) (det := by simp [Named.Op.lower])
    · intro u v hu hv
      simp [blockBudget,atomBudget,addr,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
        Finsupp.update_apply,bp u hu,bp v hv,ix u hu,ix v hv,eq,overlap,vx u hu,vx v hv]
    · intro u h
      refine ⟨evalBlock_frame (by simp [addr,writesIn,Named.Op.lower,bank,Op.writeAddress,locals]),?_⟩
      simp [addr,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,bp u h,ix u h,eq,overlap,vx u h]

theorem basisCellU (dst i j : R) (P : Memory → Prop) (p s x y : ℕ) (q : ℚ)
    (dh : 49<dst.val) (dn : (dst+1).val=dst.val+1) (jH : 49<j.val) (hp : 257<p)
    (bp : ∀ u, P u → u basis.val=(p : ℤ)) (st : ∀ u, P u → u stride.val=(s : ℤ))
    (ix : ∀ u, P u → u i.val=(x : ℤ)) (jy : ∀ u, P u → u j.val=(y : ℤ)) (lit1 : ∀ u, P u → u 45=1)
    (stored : ∀ u, P u → Rational.Pair u (p+x*s+2*y) q) :
    Fragment (basisCell dst i j) (pairWrites dst) P (fun v => Rational.Pair v dst.val q) := by
  apply UniformSupport.block (det := by simp [qread,Named.Op.lower])
  · intro u v hu hv
    obtain ⟨j48,d49,d45,d48,ep,ep',a1,a2,a3,a4,a5⟩ : j.val≠48 ∧ dst.val≠49 ∧ dst.val≠45 ∧ dst.val≠48 ∧
        ((p : ℤ)+x*s+(y+y)).toNat=p+x*s+2*y ∧ ((p : ℤ)+x*s+(y+y)+1).toNat=p+x*s+2*y+1 ∧ p+x*s+2*y≠48 ∧
        p+x*s+2*y≠49 ∧ p+x*s+2*y+1≠48 ∧ p+x*s+2*y+1≠49 ∧ p+x*s+2*y+1≠dst.val := by omega
    have bu := bp u hu; have bv := bp v hv; have su := st u hu; have sv := st v hv
    change u 164=_ at bu; change v 164=_ at bv; change u 162=_ at su; change v 162=_ at sv
    simp [basisCell,qread,blockBudget,atomBudget,addr,aux,one,basis,stride,Named.Op.lower,bank,Op.instruction,
      Op.eval,memoryAddresses,operands,Finsupp.update_apply,dn,j48,d49,d45,d48,bu,bv,su,sv,ix u hu,ix v hv,
      jy u hu,jy v hv,lit1 u hu,lit1 v hv,ep,ep',a1,a2,a3,a4,a5,d49.symm,d45.symm,d48.symm,(stored u hu).num,(stored v hv).num,
      (stored u hu).den,(stored v hv).den]
  · intro u h
    exact basisCell_path dst i j u p s x y q dh dn jH hp (bp u h) (st u h) (ix u h) (jy u h) (lit1 u h) (stored u h)

/-! ### One row product -/

structure RowIn {m d} (B : Mat m d) (z : Coeff d) (i : Fin m) (p pitch zp : ℕ) (row zz : R) (v : Memory) : Prop where
  basisAt : BasisAt B p pitch v
  coeff : CoeffAt v zp z
  ptr : v zz.val=(zp : ℤ)
  idx : v row.val=(i.val : ℤ)
  lit : Literals v

theorem RowIn.keep {m d B z i p pitch zp row zz a b} (h : @RowIn m d B z i p pitch zp row zz a)
    (rh : 100≤row.val) (zh : 100≤zz.val) (fr : SameOutside (locals 100) a b) :
    RowIn B z i p pitch zp row zz b :=
  ⟨h.basisAt.keep (by decide) fr,h.coeff.keep (by decide) fr,(fr _ (outside_reg zz zh)).trans h.ptr,
    (fr _ (outside_reg row rh)).trans h.idx,local_literals fr h.lit⟩

theorem coeff_cases {d} {zp : ℕ} {z : Coeff d} {P : Memory → Prop} (j : Fin d)
    (at_ : ∀ u, P u → CoeffAt u zp z) (hz : zp=0 ∧ z=0 ∨ 257<zp) :
    zp=0 ∧ z j=0 ∨ 257<zp ∧ ∀ u, P u → u (zp+j.val)=z j := by
  rcases hz with ⟨h0,hz0⟩|hz
  · exact Or.inl ⟨h0,by simp [hz0]⟩
  · refine Or.inr ⟨hz,fun u h => ?_⟩
    rcases at_ u h with ⟨e,_⟩|⟨_,vals⟩
    · omega
    · exact vals j

theorem positionRowU {m d} (B : Mat m d) (z : Coeff d) (i : Fin m) (p pitch zp : ℕ)
    (row zz : R) (rh : 100≤row.val) (zh : 100≤zz.val) :
    Fragment (positionRow row zz) (locals 100) (RowIn B z i p pitch zp row zz)
      (fun u => Rational.Pair u 90 (position B z i)) := by
  by_cases hp : 257<p
  swap; · exact vacuous (fun u h => hp h.basisAt.above)
  by_cases hz : zp=0 ∧ z=0 ∨ 257<zp
  swap; · exact vacuous (fun u h => hz (h.coeff.imp id And.left))
  let D := locals 100
  let W := (D.erase 92).erase 93
  let f (j : Fin d) := B i j*(z j : ℚ)
  let I (k : ℕ) (u : Memory) := RowIn B z i p pitch zp row zz u ∧ Rational.Pair u 90 (qsum f k)
  have keepR {a b} (h : RowIn B z i p pitch zp row zz a) {E : Finset ℕ} (e : E⊆D) (fr : SameOutside E a b) :
      RowIn B z i p pitch zp row zz b := h.keep rh zh (fr.mono e)
  have step (j : Fin d) : Fragment (seqs [basisCell 94 row 92,getZ 96 zz 92,op (.const 97 1),
      qbin .mul 98 94 96,qbin .add rowValue rowValue 98]) W
      (fun u => I j.val u ∧ u 92=(j.val : ℤ) ∧ u 93=((d-j.val : ℕ) : ℤ) ∧ u 45=1) (I (j.val+1)) := by
    let P0 (u : Memory) := I j.val u ∧ u 92=(j.val : ℤ) ∧ u 93=((d-j.val : ℕ) : ℤ) ∧ u 45=1
    let P1 (u : Memory) := I j.val u ∧ u 92=(j.val : ℤ) ∧ Rational.Pair u 94 (B i j)
    let P2 (u : Memory) := P1 u ∧ u 96=z j
    let P3 (u : Memory) := P2 u ∧ u 97=1
    let P4 (u : Memory) := I j.val u ∧ Rational.Pair u 98 (f j)
    have s1 : Fragment (basisCell 94 row 92) W P0 P1 := by
      apply SlideCount.retain (basisCellU 94 row 92 P0 p pitch i.val j.val (B i j) (by decide) (by decide) (by decide) hp
        (fun u h => h.1.1.basisAt.first) (fun u h => h.1.1.basisAt.pitch) (fun u h => h.1.1.idx) (fun u h => h.2.1)
        (fun u h => h.2.2.2) (fun u h => h.1.1.basisAt.cell i j)) (by decide)
      intro a b h fr out
      exact ⟨⟨keepR h.1.1 (by decide) fr,keepPair fr (by decide) (by decide) h.1.2⟩,(fr 92 (by decide)).trans h.2.1,out⟩
    have s2 : Fragment (getZ 96 zz 92) W P1 P2 := by
      apply SlideCount.retain (getZU 96 zz 92 P1 zp j.val (z j) (fun u h => h.1.1.ptr) (fun u h => h.2.1)
        (coeff_cases j (fun u h => h.1.1.coeff) hz)) (by decide)
      intro a b h fr out
      exact ⟨⟨⟨keepR h.1.1 (by decide) fr,keepPair fr (by decide) (by decide) h.1.2⟩,(fr 92 (by decide)).trans h.2.1,
        keepPair fr (by decide) (by decide) h.2.2⟩,out⟩
    have s3 : Fragment (op (.const 97 1)) W P2 P3 := by
      apply SlideCount.retain (SlideSwitch.literal {97} 97 1 (by simp) P2) (by decide)
      intro a b h fr out
      exact ⟨⟨⟨⟨keepR h.1.1.1 (by decide) fr,keepPair fr (by decide) (by decide) h.1.1.2⟩,(fr 92 (by decide)).trans h.1.2.1,
        keepPair fr (by decide) (by decide) h.1.2.2⟩,(fr 96 (by decide)).trans h.2⟩,out⟩
    have s4 : Fragment (qbin .mul 98 94 96) W P3 P4 := by
      apply SlideCount.retain ((qbinU .mul 98 94 96 (B i j) (z j : ℚ) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).weaken (P' := P3) (fun u h => ⟨h.1.1.1.1.lit,h.1.1.2.2,
          ⟨by simp [h.1.2],by simp [h.2]⟩⟩) (fun _ => id)) (by decide)
      intro a b h fr out
      exact ⟨⟨keepR h.1.1.1.1 (by decide) fr,keepPair fr (by decide) (by decide) h.1.1.1.2⟩,
        by simpa [f,Rational.Kind.value] using out⟩
    have s5 : Fragment (qbin .add rowValue rowValue 98) W P4 (I (j.val+1)) := by
      apply SlideCount.retain ((qbinU .add rowValue rowValue 98 (qsum f j.val) (f j) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).weaken (P' := P4) (fun u h => ⟨h.1.1.lit,h.1.2,h.2⟩) (fun _ => id)) (by decide)
      intro a b h fr out
      exact ⟨keepR h.1.1 (by decide) fr,by simpa [rowValue,qsum_next f j,Rational.Kind.value] using out⟩
    exact s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (SlideSwitch.skip W _)))))
  have loop := UniformSupport.times 92 93 rank _ d I W (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun j a b fr h => ⟨keepR h.1 (by decide) fr,keepPair fr (by decide) (by decide) h.2⟩) step
  have init : Fragment (block (qset rowValue 0)) D (RowIn B z i p pitch zp row zz)
      (fun u => I 0 u ∧ u rank.val=(d : ℤ) ∧ u 44=0 ∧ u 45=1) := by
    apply SlideCount.retain (pairZeroU rowValue (by decide) (RowIn B z i p pitch zp row zz)) (by decide)
    intro a b h fr out
    have k := keepR h (by decide) fr
    exact ⟨⟨k,by simpa [rowValue] using out⟩,k.basisAt.columns,k.lit.1,k.lit.2.1⟩
  have body := init.seq ((SlideCount.retain loop (by decide) (fun _ _ _ _ h => h)).seq (SlideSwitch.skip D (I d)))
  exact body.weaken (fun _ => id) (fun u h => by simpa [qsum_full,f,position,Matrix.mulVec,dotProduct] using h.2)

/-! ### Origin score -/

structure ScoreIn {m d} (B : Mat m d) (z : Coeff d) (p s zp : ℕ) (zr : R) (v : Memory) : Prop where
  basisAt : BasisAt B p s v
  coeff : CoeffAt v zp z
  ptr : v zr.val=(zp : ℤ)
  lit : Literals v

theorem ScoreIn.keep {m d B z p s zp zr a b} (h : @ScoreIn m d B z p s zp zr a)
    (zh : 110≤zr.val) (fr : SameOutside (locals 110) a b) : ScoreIn B z p s zp zr b :=
  ⟨h.basisAt.keep (by decide) fr,h.coeff.keep (by decide) fr,(fr _ (outside_reg zr zh)).trans h.ptr,local_literals fr h.lit⟩

theorem originScoreU {m d} (B : Mat m d) (z : Coeff d) (p s zp : ℕ) (zr : R) (zh : 110≤zr.val) :
    Fragment (scoreCode zero zr) (locals 110) (ScoreIn B z p s zp zr)
      (fun u => Rational.Pair u 108 (C5.score B 0 z)) := by
  let D := locals 110
  let W := (D.erase 100).erase 101
  let term (i : Fin m) := (position B z i)^2
  let I (k : ℕ) (u : Memory) := ScoreIn B z p s zp zr u ∧ Rational.Pair u 108 (qsum term k)
  have keepS {a b} (h : ScoreIn B z p s zp zr a) {E : Finset ℕ} (e : E⊆D) (fr : SameOutside E a b) :
      ScoreIn B z p s zp zr b := h.keep zh (fr.mono e)
  have step (i : Fin m) : Fragment (seqs [positionRow 100 zr,getQ 102 zero 100,qbin .add 104 102 rowValue,
      qbin .mul 106 104 104,qbin .add metric metric 106]) W
      (fun u => I i.val u ∧ u 100=(i.val : ℤ) ∧ u 101=((m-i.val : ℕ) : ℤ) ∧ u 45=1) (I (i.val+1)) := by
    let P0 (u : Memory) := I i.val u ∧ u 100=(i.val : ℤ) ∧ u 101=((m-i.val : ℕ) : ℤ) ∧ u 45=1
    let P1 (u : Memory) := I i.val u ∧ Rational.Pair u 90 (position B z i)
    let P2 (u : Memory) := P1 u ∧ Rational.Pair u 102 0
    let P3 (u : Memory) := I i.val u ∧ Rational.Pair u 104 (position B z i)
    let P4 (u : Memory) := I i.val u ∧ Rational.Pair u 106 (term i)
    have t1 : Fragment (positionRow 100 zr) W P0 P1 := by
      apply SlideCount.retain ((positionRowU B z i p s zp 100 zr (by decide) (by omega)).weaken (P' := P0)
        (fun u h => ⟨h.1.1.basisAt,h.1.1.coeff,h.1.1.ptr,h.2.1,h.1.1.lit⟩) (fun _ => id)) (by decide)
      intro a b h fr out
      exact ⟨⟨keepS h.1.1 (by decide) fr,keepPair fr (by decide) (by decide) h.1.2⟩,out⟩
    have t2 : Fragment (getQ 102 zero 100) W P1 P2 := by
      apply SlideCount.retain (getQNullU 102 zero 100 P1 (by decide) (by decide) (fun u h => h.1.1.lit.1)) (by decide)
      intro a b h fr out
      exact ⟨⟨⟨keepS h.1.1 (by decide) fr,keepPair fr (by decide) (by decide) h.1.2⟩,keepPair fr (by decide) (by decide) h.2⟩,out⟩
    have t3 : Fragment (qbin .add 104 102 rowValue) W P2 P3 := by
      apply SlideCount.retain ((qbinU .add 104 102 rowValue 0 (position B z i) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).weaken (P' := P2) (fun u h => ⟨h.1.1.1.lit,h.2,h.1.2⟩) (fun _ => id)) (by decide)
      intro a b h fr out
      exact ⟨⟨keepS h.1.1.1 (by decide) fr,keepPair fr (by decide) (by decide) h.1.1.2⟩,by simpa [Rational.Kind.value] using out⟩
    have t4 : Fragment (qbin .mul 106 104 104) W P3 P4 := by
      apply SlideCount.retain ((qbinU .mul 106 104 104 (position B z i) (position B z i) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).weaken (P' := P3) (fun u h => ⟨h.1.1.lit,h.2,h.2⟩) (fun _ => id)) (by decide)
      intro a b h fr out
      exact ⟨⟨keepS h.1.1 (by decide) fr,keepPair fr (by decide) (by decide) h.1.2⟩,
        by simpa [term,pow_two,Rational.Kind.value] using out⟩
    have t5 : Fragment (qbin .add metric metric 106) W P4 (I (i.val+1)) := by
      apply SlideCount.retain ((qbinU .add metric metric 106 (qsum term i.val) (term i) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).weaken (P' := P4) (fun u h => ⟨h.1.1.lit,h.1.2,h.2⟩) (fun _ => id)) (by decide)
      intro a b h fr out
      exact ⟨keepS h.1.1 (by decide) fr,by simpa [metric,qsum_next term i,Rational.Kind.value] using out⟩
    exact t1.seq (t2.seq (t3.seq (t4.seq (t5.seq (SlideSwitch.skip W _)))))
  have loop := UniformSupport.times 100 101 rows _ m I W (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun j a b fr h => ⟨keepS h.1 (by decide) fr,keepPair fr (by decide) (by decide) h.2⟩) step
  have init : Fragment (block (qset metric 0)) D (ScoreIn B z p s zp zr)
      (fun u => I 0 u ∧ u rows.val=(m : ℤ) ∧ u 44=0 ∧ u 45=1) := by
    apply SlideCount.retain (pairZeroU metric (by decide) (ScoreIn B z p s zp zr)) (by decide)
    intro a b h fr out
    have k := keepS h (by decide) fr
    exact ⟨⟨k,by simpa [metric] using out⟩,k.basisAt.height,k.lit.1,k.lit.2.1⟩
  have body := init.seq ((SlideCount.retain loop (by decide) (fun _ _ _ _ h => h)).seq (SlideSwitch.skip D (I m)))
  exact body.weaken (fun _ => id) (fun u h => by simpa [term,C5.score,normSq] using h.2)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPreparedScore
