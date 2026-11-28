import LinftySVP.Layered.Impl.ReduceBasis.KernEmbed

/-! The plane copy `SlideMatrices.copyMat` in the public window. This is
`Top.copyPlaneP` (ctop, `TopPublicCopy`) restated here with the same proof, so
that `project` and `apply` need no copy premise. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps

theorem wordBits' {m d} (A : Mat m d) (X : ℕ)
    (h : ∀ r c, bits (A r c).num ≤ X ∧ bits (((A r c).den : ℕ) : ℤ) ≤ X) : ∀ i, bits (SlideWire.word A i) ≤ X := by
  intro i
  unfold SlideWire.word
  generalize SlideWire.coords m d i = k
  obtain ⟨r,c,b⟩ := k
  dsimp only
  split_ifs
  · exact (h r c).1
  · exact (h r c).2

/-- `SlideCopy.run` in the public window: both arrays below hi and every
copied word within the window's operand width. -/
theorem copyCodeP' (w : Window) {n} (x : Fin n → ℤ) (src dst : ℕ) (high : 256<w.hi) (hs : 257<src)
    (srcEnd : src+n ≤ w.hi) (dstEnd : dst+n ≤ w.hi) (wide : ∀ i, bits (x i) ≤ (w.env 0).width) :
    Top.PFrag w SlideCopy.code (SlideCopy.area dst n) (SlideCopy.Input x src dst) (fun v => ∀ i, v (dst+i.val)=x i)
      (2+(n*(4+6)+3)) := by
  let regs (u : Memory) := u 161=(n : ℤ) ∧ u 164=(src : ℤ) ∧ u 166=(dst : ℤ)
  let P (k : ℕ) (u : Memory) := regs u ∧ 257<src ∧ 257<dst ∧ (dst ≤ src ∨ src+n ≤ dst) ∧
    (∀ i : Fin n, k ≤ i.val → u (src+i.val)=x i) ∧ (∀ i : Fin n, i.val<k → u (dst+i.val)=x i)
  have sub : SlideCount.scratch SlideCopy.ctr⊆SlideCopy.area dst n :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have go := countPF w SlideCopy.ctr n _ (block SlideCopy.ops) P 4 sub high (by omega) (fun _ _ h => h.1.1) (by
    rintro k a b fr ⟨⟨len,ap,bp⟩,ha,hb,sep,l,r⟩
    refine ⟨⟨(fr 161 (by decide)).trans len,(fr 164 (by decide)).trans ap,(fr 166 (by decide)).trans bp⟩,ha,hb,sep,?_,?_⟩
    · intro i hi; exact (fr _ (by simp [SlideCount.scratch,SlideCopy.ctr,Port.reg,show ctl=256 from rfl]; omega)).trans (l i hi)
    · intro i hi; exact (fr _ (by simp [SlideCount.scratch,SlideCopy.ctr,Port.reg,show ctl=256 from rfl]; omega)).trans (r i hi))
    (by
      intro i
      rintro a ⟨⟨⟨len,ap,bp⟩,ha,hb,sep,l,r⟩,head⟩
      have ix : a 178=(i.val : ℤ) := head.1
      have sloc : ((src : ℤ)+i.val).toNat=src+i.val := by omega
      have dloc : ((dst : ℤ)+i.val).toNat=dst+i.val := by omega
      have an : src+i.val≠140 := by omega
      have src_i : a (src+i.val)=x i := l i le_rfl
      refine ⟨evalBlock SlideCopy.ops a,4,Steps.block _ ?_,le_rfl,?_⟩
      · simp [safeBlock,SlideCopy.ops,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
          Finsupp.update_apply,ap,bp,ix,sloc,dloc,an,src_i]
        (repeat' apply And.intro) <;> first
          | omega
          | exact wide i
          | exact Top.abBelow (by omega)
          | exact Top.bitsBelow (by omega)
          | (rw [← Nat.cast_add]; exact Top.bitsBelow (by omega))
      · let S : Finset ℕ := {140,141,dst+i.val}
        have fr : SameOutside S a (evalBlock SlideCopy.ops a) := evalBlock_frame (by
          simp [SlideCopy.ops,S,writesIn,Op.writeAddress,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,bp,ix,dloc])
        have cut : S⊆SlideCopy.area dst n := by
          intro z hit
          rcases Finset.mem_insert.mp hit with rfl|hit
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
          rcases Finset.mem_insert.mp hit with rfl|hit
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp))
          obtain rfl : z=dst+i.val := Finset.mem_singleton.mp hit
          exact Finset.mem_union_right _ (by simp)
        refine ⟨fr.mono cut,⟨⟨(fr 161 (by simp [S]; omega)).trans len,(fr 164 (by simp [S]; omega)).trans ap,
          (fr 166 (by simp [S]; omega)).trans bp⟩,ha,hb,sep,?_,?_⟩,(fr 178 (by simp [S]; omega)).trans ix⟩
        · intro j bound; exact (fr _ (by simp [S]; have := j.isLt; omega)).trans (l j (by omega))
        · intro j bound
          by_cases eq : j=i
          · subst j
            simp [SlideCopy.ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ix,ap,bp,sloc,dloc,an,
              src_i]
          · have ne : j.val≠i.val := fun e => eq (Fin.ext e)
            exact (fr _ (by simp [S,ne]; omega)).trans (r j (by omega)))
  apply go.weaken
  · intro u h; exact ⟨⟨h.size,h.source,h.dest⟩,h.sourceHigh,h.destHigh,h.forward,fun i _ => h.data i,by simp⟩
  · intro _ _ _ _ h i; exact h.2.2.2.2.2 i i.isLt
  · exact fun _ h => h
  · exact le_rfl

open SlideMemory (Slice Known Journal reg field basis) in
/-- The copy kernel as a public rule on known slices. -/
theorem copyRuleP' (w : Window) {n} (x : Fin n → ℤ) (src dst : ℕ) (high : 256<w.hi) (hs : 257<src) (hd : 257<dst)
    (sep : dst ≤ src ∨ src+n ≤ dst) (srcEnd : src+n ≤ w.hi) (dstEnd : dst+n ≤ w.hi)
    (wide : ∀ i, bits (x i) ≤ (w.env 0).width) :
    Top.PRule w SlideCopy.code (SlideCopy.area dst n) [reg 161 n,reg 164 src,reg 166 dst,⟨src,n,x⟩] [⟨dst,n,x⟩]
      (2+(n*(4+6)+3)) := by
  apply (copyCodeP' w x src dst high hs srcEnd dstEnd wide).weaken
  · intro u h
    simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
    exact ⟨h.1,h.2.1,h.2.2.1,hs,hd,sep,h.2.2.2⟩
  · intro _ v _ _ h; exact ⟨h,trivial⟩
  · exact fun _ h => h
  · exact le_rfl

macro "kcopy_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (SlideMemory.park_scalar ..).mpr <;> simp [SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,Port.reg,
        SlideMemory.copyWrites,SlideMemory.fieldWrites,SlideDescriptors.bank,show ctl=256 from rfl] <;> omega)
    | (apply SlideMemory.park_plane; intro _ _ _; simp [SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,Port.reg,
        SlideMemory.copyWrites,SlideMemory.fieldWrites,SlideDescriptors.bank,show ctl=256 from rfl] at * <;> omega)))
macro "kcopy_writes" : tactic => `(tactic|
  (intro i h; simp [SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,Port.reg,SlideMemory.copyWrites,
    SlideMemory.fieldWrites,SlideDescriptors.bank,show ctl=256 from rfl] at h ⊢; omega))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· kcopy_reads); (· kcopy_writes)))
open SlideMemory (Slice Known Journal reg field basis) in
/-- `SlideMemory.copyPlane` in the public window. -/
theorem copyPlaneP' (w : Window) {m d} (A : Mat m d) (fp ms ds ss ts src dst : ℕ) (hf : 257<fp) (hs : 257<src)
    (hd : 257<dst) (apart : src+2*(m*d) ≤ fp+48 ∨ fp+48<src) (si : ss≠48) (di : ts≠48)
    (sep : dst ≤ src ∨ src+2*(m*d) ≤ dst) (slots : fp+50<w.hi) (hms : ms<50) (hds : ds<50)
    (hss : ss<50) (hts : ts<50) (mb : m<w.hi) (db : d<w.hi)
    (srcEnd : src+2*(m*d) ≤ w.hi) (dstEnd : dst+2*(m*d) ≤ w.hi) (srcLt : src<w.hi) (dstLt : dst<w.hi)
    (wide : ∀ i, bits (SlideWire.word A i) ≤ (w.env 0).width) :
    Top.PRule w (SlideMatrices.copyMat ms ds ss ts) (SlideMemory.copyWrites fp dst (2*(m*d)))
      [reg 3 fp,field fp ms m,field fp ds d,field fp ss src,field fp ts dst,basis src A] [basis dst A]
      (11+(3+(3+(3+((2+(2*(m*d)*(4+6)+3))+0))))) := by
  apply Top.beginP
  adv (Top.PFrag.weaken (Top.twoWordsP w fp 48 ms ds m d hf (by omega) (by omega) (by omega) mb db (by omega))
    (P' := Known [reg 3 fp,field fp ms m,field fp ds d]) (Q' := Known [field fp 48 (2*(m*d))])
    (fun _ h => h) (fun _ _ _ _ h => by rw [two_mul]; exact h) (fun _ h => h) le_rfl)
  adv (Top.loadP w fp 48 (2*(m*d)) 161 hf (by omega) (by omega))
  adv (Top.loadP w fp ss src 164 hf (by omega) (by omega))
  adv (Top.loadP w fp ts dst 166 hf (by omega) (by omega))
  have cr : Top.PRule w SlideCopy.code (SlideCopy.area dst (2*(m*d)))
      [reg 161 (2*(m*d)),reg 164 src,reg 166 dst,basis src A] [basis dst A] (2+(2*(m*d)*(4+6)+3)) :=
    copyRuleP' w (SlideWire.word A) src dst (by omega) hs hd sep srcEnd dstEnd wide
  adv cr
  exact Top.finishP (by kcopy_reads)

open SlideMemory (Slice Known reg field) in
/-- **`project`** (`SlideMemory.blockFrame`) in the public window with no
sub-rule premise: copies (`copyPlaneP'`), descriptor loads, the block kernel
and the pointer store are all proved. -/
theorem blockFramePublic (w : Window) {m d : ℕ} (B : Mat m d) (fp p src dst bs ss ls os start len W : ℕ)
    (hf : 257<fp) (frameEnd : fp+96 ≤ p) (fromB : SlideMemory.Buffer fp p src (2*(m*d)))
    (toB : SlideMemory.Buffer fp p dst (2*(m*len))) (hb : bs<42) (hs : ss<42) (hl : ls<42) (ho : os<42)
    (wd : Widths m W (w.env 0).width) (G : GramWidth B W)
    (wBlock : ∀ r c, Rational.Width (C5.block B start len r c) W)
    (lim : SlideBlock.limit p m d len < w.hi) (sT : start+len < w.hi) (lT : 2*len ≤ w.hi)
    (mb : m<w.hi) (db : d<w.hi) :
    Top.PRule w (SlideMatrices.blockMatrix 0 1 bs ss ls os) (SlideMemory.blockArea fp p m d len dst)
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp bs src,field fp ss start,field fp ls len,
        field fp os dst,field fp 11 p,SlideMemory.basis src B]
      [SlideMemory.basis dst (C5.block B start len)]
      ((11+(3+(3+(3+((2+(2*(m*d)*(4+6)+3))+0)))))+(9+(3+(3+(blockSteps m d len W+
        (3+((11+(3+(3+(3+((2+(2*(m*len)*(4+6)+3))+0)))))+0))))))) := by
  have srcHi := fromB.high
  have dstHi := toB.high
  have srcEnd := fromB.ending
  have dstEnd := toB.ending
  have srcFrame := fromB.separated
  have dstFrame := toB.separated
  change src+2*(m*d) ≤ fp ∨ fp+96 ≤ src at srcFrame
  change dst+2*(m*len) ≤ fp ∨ fp+96 ≤ dst at dstFrame
  let target := SlideBlock.target p m d
  have room : p+2*(m*d) ≤ target := by
    dsimp [target,SlideBlock.target,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have unf := lim
  unfold SlideBlock.limit SlideBlock.target Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at unf
  have tl : target+2*(m*len) < w.hi := lim
  have wX := wd.le
  apply blockFrameP w B fp p src dst bs ss ls os start len W _ _ hf frameEnd fromB toB hb hs hl ho ?_ ?_ wd G lim sT lT
  · exact copyPlaneP' w B fp 0 1 bs 11 src p hf (by omega) (by omega) (by omega) (by omega) (by decide)
      (Or.inr (by omega)) (by omega) (by decide) (by decide) (by omega) (by decide) mb db (by omega) (by omega)
      (by omega) (by omega) (wordBits' B _ (fun r c => ⟨(G.basis r c).num.trans wX,(G.basis r c).den.trans wX⟩))
  · exact copyPlaneP' w (C5.block B start len) fp 0 ls 42 os target dst hf (by omega) (by omega) (by omega)
      (by decide) (by omega) (by omega) (by omega) (by decide) (by omega) (by decide) (by omega) mb (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (wordBits' _ _ (fun r c => ⟨(wBlock r c).num.trans wX,(wBlock r c).den.trans wX⟩))

open SlideMemory (Slice Known reg field) in
/-- **`apply`** (`SlideMemory.applyFrame`) in the public window with no
sub-rule premise. -/
theorem applyFramePublic (w : Window) {m d : ℕ} (a : SlideMemory.MatrixRoom m d) (bs us os : ℕ)
    (hb : bs<42) (hu : us<42) (ho : os<42) (B : Mat m d) (U : Change d) (W : ℕ)
    (hd : 0<d) (wB : ∀ r k, Rational.Width (B r k) W) (wU : ∀ k j, Rational.Width (U k j : ℚ) W)
    (wd : W ≤ (w.env 0).width) (hD : 1+d*(2*W+1) ≤ (w.env 0).width)
    (wA : ∀ r j, Rational.Width (applyChange B U r j) (w.env 0).width)
    (lim : LLL.limit a.p m d < w.hi) (mb : m<w.hi) (db : d<w.hi) :
    Top.PRule w (SlideMatrices.applyChange 0 1 bs us os) (SlideMemory.applyArea a)
      (SlideMemory.applyInputs a 0 1 bs us os B U) [SlideMemory.basis a.out (applyChange B U)]
      (39+(3+(3+((11+(3+(3+(3+((2+(2*(m*d)*(4+6)+3))+0)))))+((11+(3+(3+(3+((2+(2*(d*d)*(4+6)+3))+0)))))+
        ((39+(applySteps m d W+0))+((11+(3+(3+(3+((2+(2*(m*d)*(4+6)+3))+0)))))+0))))))) := by
  have hf := a.high
  have fpEnd := a.frameEnd
  have bHigh := a.basisFrame.high
  have uHigh := a.changeFrame.high
  have outHigh := a.outFrame.high
  have bFrame := a.basisFrame.separated
  have uFrame := a.changeFrame.separated
  have oFrame := a.outFrame.separated
  have bEnd := a.basisEnd
  have uEnd := a.changeEnd
  have oEnd := a.outEnd
  obtain ⟨pEnd,rEnd,auxEnd⟩ := SlideMemory.numericalRoom a.p m d
  change a.fp+96 ≤ a.p at fpEnd
  change a.b+2*(m*d) ≤ a.fp ∨ a.fp+96 ≤ a.b at bFrame
  change a.u+2*(d*d) ≤ a.fp ∨ a.fp+96 ≤ a.u at uFrame
  change a.out+2*(m*d) ≤ a.fp ∨ a.fp+96 ≤ a.out at oFrame
  let up := LLL.uBase a.p m d
  let rp := SizePass.baseR a.p m d
  let extent := LLL.limit a.p m d
  change a.p+2*(m*d) ≤ rp at pEnd
  change rp+2*(m*d)=up at rEnd
  change up+2*(d*d) ≤ extent at auxEnd
  have ext : extent<w.hi := lim
  apply applyFrameP w a bs us os hb hu ho B U W _ _ _ ?_ ?_ ?_ hd wB wU hD wA lim
  · exact copyPlaneP' w B a.fp 0 1 bs 11 a.b a.p hf bHigh (by omega) (by omega) (by omega) (by decide)
      (Or.inr (by omega)) (by omega) (by decide) (by decide) (by omega) (by decide) mb db (by omega) (by omega)
      (by omega) (by omega) (wordBits' B _ (fun r c => ⟨(wB r c).num.trans wd,(wB r c).den.trans wd⟩))
  · exact copyPlaneP' w (SlideWire.changeGrid U) a.fp 1 1 us 42 a.u up hf uHigh (by omega) (by omega)
      (by omega) (by decide) (Or.inr (by omega)) (by omega) (by decide) (by decide) (by omega) (by decide) db db
      (by omega) (by omega) (by omega) (by omega)
      (wordBits' _ _ (fun r c => ⟨(wU c r).num.trans wd,(wU c r).den.trans wd⟩))
  · exact copyPlaneP' w (applyChange B U) a.fp 0 1 43 os rp a.out hf (by omega) outHigh (by omega) (by decide)
      (by omega) (Or.inl (by omega)) (by omega) (by decide) (by decide) (by decide) (by omega) mb db (by omega)
      (by omega) (by omega) (by omega) (wordBits' _ _ (fun r c => ⟨(wA r c).num,(wA r c).den⟩))

open Preprocessing FasterSVP.GDD26 in
/-- The block entries are partial projections (or zero), so `GramWidth` bounds them. -/
theorem blockWidth {m d : ℕ} {B : Mat m d} {W : ℕ} (G : GramWidth B W) (hW : 1 ≤ W) (start len : ℕ) :
    ∀ r c, Rational.Width (C5.block B start len r c) W := by
  intro r c
  by_cases h : start+c.val < d
  · have e := congrFun (Gram.projected_block B start len c h) r
    change C5.block B start len r c=_ at e
    rw [e]; exact G.resid ⟨_,h⟩ start (by simp) r
  · have zero : col (C5.block B start len) c=0 := by funext r; simp [col,C5.block,h]
    have z : C5.block B start len r c=0 := congrFun zero r
    rw [z]; exact ⟨by simp [FasterSVP.RAM.bits],by simpa using bits_one.trans_le hW⟩

open SlideMemory (Slice Known reg field) in
/-- `blockFramePublic` with the block widths derived from `GramWidth`. -/
theorem blockFrameGram (w : Window) {m d : ℕ} (B : Mat m d) (fp p src dst bs ss ls os start len W : ℕ)
    (hf : 257<fp) (frameEnd : fp+96 ≤ p) (fromB : SlideMemory.Buffer fp p src (2*(m*d)))
    (toB : SlideMemory.Buffer fp p dst (2*(m*len))) (hb : bs<42) (hs : ss<42) (hl : ls<42) (ho : os<42)
    (wd : Widths m W (w.env 0).width) (G : GramWidth B W)
    (lim : SlideBlock.limit p m d len < w.hi) (sT : start+len < w.hi) (lT : 2*len ≤ w.hi)
    (mb : m<w.hi) (db : d<w.hi) :
    Top.PRule w (SlideMatrices.blockMatrix 0 1 bs ss ls os) (SlideMemory.blockArea fp p m d len dst)
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp bs src,field fp ss start,field fp ls len,
        field fp os dst,field fp 11 p,SlideMemory.basis src B]
      [SlideMemory.basis dst (C5.block B start len)]
      ((11+(3+(3+(3+((2+(2*(m*d)*(4+6)+3))+0)))))+(9+(3+(3+(blockSteps m d len W+
        (3+((11+(3+(3+(3+((2+(2*(m*len)*(4+6)+3))+0)))))+0))))))) :=
  blockFramePublic w B fp p src dst bs ss ls os start len W hf frameEnd fromB toB hb hs hl ho wd G
    (blockWidth G wd.one start len) lim sT lT mb db

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern
