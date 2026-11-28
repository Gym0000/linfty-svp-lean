import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitProjectKernelsV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactDualReturnV5
import LinftySVP.Layered.Impl.ReduceBasis.KernDualTransfer
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowFinishProduct

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory RegisterBounds
open ConditionBank (code)
open FasterSVP.GDD26 (intMatrixRat)
open private KernDual.pairTableP from LinftySVP.Layered.Impl.ReduceBasis.KernDualTransfer
open private C5.ArithmeticProof.cast_unit from LinftySVP.Layered.Proofs.C5.Arithmetic
open private descriptorProof from LinftySVP.Layered.Impl.ReduceBasis.MVExactOperandBanksV4
open private protectP from LinftySVP.Layered.Impl.ReduceBasis.MVExactProjectionBankV5

section
local macro "dual_bounds" : tactic => `(tactic|
  (simp only [transposeWrites,projectWrites,numericalBank,RegisterBounds.holes,basicWrites,Face.bankArea,
    SlidePlane.region,SlidePlane.table,SlidePlane.locals,SlideCount.scratch,SlideMatrices.row,SlideMatrices.col,
    Port.reg,SizePass.owned,Finset.mem_union,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_Ico,Finset.mem_Icc,show ctl=256 from rfl] at * <;> omega))
local macro "dual_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; exact fun h => (Finset.mem_sdiff.mp h).2 (by decide))
    | (apply (park_scalar ..).mpr; simp (config := {failIfUnchanged := false}) [transposeWrites,numericalBank,RegisterBounds.holes,Face.bankArea] <;> omega)
    | (apply (park_scalar ..).mpr; dual_bounds)
    | (apply park_plane; intro i lo hi; dual_bounds)))
set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· dual_reads); (· intro i h; dual_bounds)))

theorem visitTransposeIn (w : Window) {d} (A : Mat d d) (fp src dst ds ss os : ℕ) (hf : 257<fp) (hs : 257<src)
    (hd : 257<dst) (gap : src+2*(d*d) ≤ dst ∨ dst+2*(d*d) ≤ src)
    (slots : fp+96≤w.hi) (dsSmall : ds<96) (ssSmall : ss<96) (osSmall : os<96)
    (dim : d<w.hi) (se : src+2*(d*d)<w.hi) (de : dst+2*(d*d)<w.hi)
    (wide : ∀ i j, Rational.Width (A i j) (w.env 0).width) :
    Top.PRule w (code (SlideMatrices.transfer false ds ds ss os)) (transposeWrites dst d)
      [reg 14 fp,field fp ds d,field fp ss src,field fp os dst,SlideMemory.basis src A]
      [SlideMemory.basis dst A.transpose] (SlideTransfer.frameFee false d d) := by
  change Top.PRule w (seqs [code (SlideWorkspace.basic ds ds ss),readParent os 166,code (SlideMatrices.transferCode false)]) _ _ _ _
  rw [show SlideTransfer.frameFee false d d=9+(3+(SlideTransfer.tableFee false d d+0)) by unfold SlideTransfer.frameFee; omega]
  apply Top.beginP
  adv (glueBasic w fp ds ds ss d d src hf slots dsSmall dsSmall ssSmall dim dim (by omega))
  adv (read_parent_in w fp os dst 166 hf (by omega) (Top.bitsBelow (by omega)))
  have raw := ShortPage.recoverPaid (transpose_raw A src dst hs hd gap) (w := w) (fun u h => by
    obtain ⟨v,k,st,_⟩ := KernDual.pairTableP w A src dst hs hd gap dim se.le de.le wide u h
    exact ⟨v,k,st⟩)
  apply Top.advanceP raw
  · dual_reads
  · exact fun _ => id
  exact Top.finishP (by dual_reads)

theorem visitReturnDualIn (w : Window) {d W} (U : Change d) (fp p up dst : ℕ) (hf : 257<fp) (arena : fp+96 ≤ p)
    (source : Buffer fp p up (2*(d*d))) (out : Buffer fp p dst (2*(d*d))) (unit : IsUnit U.det)
    (dim : d<w.hi) (top : LLL.limit p d d < w.hi)
    (wd : KernDual.DualWidths (intMatrixRat U) W (w.env 0).width) :
    Top.PRule w (code (SlideMatrices.returnDual 55 22 23)) (projectWrites fp p (SizePass.limit p d d) dst (2*(d*d)))
      [reg 14 fp,field fp 55 d,field fp 22 up,field fp 23 dst,field fp 11 p,SlideMemory.change up U]
      [SlideMemory.change dst (returnDual U)] (returnFee U) := by
  have ue := source.ending; have de := out.ending
  let rp := SizePass.baseR p d d
  have lower : p+2*(d*d) ≤ rp := (numericalRoom p d d).1
  have boundary : rp+2*(d*d)=SizePass.limit p d d := rfl
  have cap : SizePass.limit p d d≤LLL.limit p d d := by unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase; omega
  have wide (i j) := Kern.width_mono (wd.gram.basis j i) wd.arithmetic.le
  have result := KernDual.resultWidth wd true true
  rw [SlideDual.return_eq] at result
  have first := visitTransposeIn w (SlideWire.changeGrid U) fp up p 55 22 11 hf (source.high) (by omega) (Or.inl ue)
    (by omega) (by decide) (by decide) (by decide) dim (by omega) (by omega) wide
  change Top.PRule w _ _ _ [SlideMemory.basis p (intMatrixRat U)] _ at first
  have kernel := dual_bank_in w (intMatrixRat U) true p (by omega)
    (Matrix.linearIndependent_cols_of_det_ne_zero (C5.ArithmeticProof.cast_unit U unit).ne_zero) top.le dim.le wd
  rw [SlideDual.return_eq] at kernel
  change Top.PRule w (seqs [code (SlideMatrices.transfer false 55 55 22 11),code (SlideWorkspace.basic 55 55 11),
    code (SlideDual.code true true),writeParent 42 173,code (SlideMatrices.transfer false 55 55 42 23)]) _ _ _ _
  apply Top.beginP
  adv first
  adv (glueBasic w fp 55 55 11 d d p hf (by omega) (by decide) (by decide) (by decide) dim dim (by omega))
  adv kernel
  adv (write_parent_in w fp 42 rp 173 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  adv (visitTransposeIn w (intMatrixRat (returnDual U)) fp rp dst 55 42 23 hf (by omega) (out.high) (Or.inr (by omega))
    (by omega) (by decide) (by decide) (by decide) dim (by omega) (by omega) result)
  exact Top.finishP (by dual_reads)
end

theorem visitSquareLayout (w : Window) (fp ds d p : ℕ) (hf : 257<fp) (hp : 257<p)
    (slots : fp+96≤w.hi) (dim : ds<96) (dh : d<w.hi) (ph : p<w.hi) (lim : LLL.limit p d d≤w.hi) :
    Top.PRule w (ConditionBank.code (SlideWorkspace.layout ds ds 11)) numericalBank
      [reg 14 fp,field fp ds d,field fp ds d,field fp 11 p]
      [reg 194 (LLL.uBase p d d),reg 172 (SizePass.baseU p d d),reg 195 (LLL.vBase p d d)] 38 := by
  have raw := descriptorProof.sharpen (SlideStraightCost.paid (SlideDescriptors.prepare p d d)
    (show _=some 29 from rfl)) (fun u h => matrix_holds hp h.1 h.2.1 h.2.2)
  have kernel := Kern2.paidP (w := w) raw (fun u h => by
    obtain ⟨v,k,s,_⟩ := Kern.prepareP w p d d hp lim u h
    exact ⟨v,k,s⟩)
  intro u pre
  obtain ⟨v,i,a,first,fr,desc⟩ := glueBasic w fp ds ds 11 d d p hf slots dim dim (by decide) dh dh ph u pre
  obtain ⟨z,k,b,last,fb,full⟩ := kernel v ⟨(scalar_holds ..).mp desc.1,
    (scalar_holds ..).mp desc.2.1,(scalar_holds ..).mp desc.2.2.1⟩
  refine ⟨z,i+k,a.seq b,by omega,(fr.mono (by decide : basicWrites⊆numericalBank)).trans (fb.mono ?_),
    (scalar_holds ..).mpr (full 34 _ rfl),(scalar_holds ..).mpr (full 12 _ rfl),
    (scalar_holds ..).mpr (full 35 _ rfl),trivial⟩
  intro i hit
  exact Finset.mem_sdiff.mpr ⟨by have := (Finset.mem_sdiff.mp hit).1; simpa [SlideDescriptors.bank,Face.bankArea] using this,
    (Finset.mem_sdiff.mp hit).2⟩

private def squareProof : BankProof (.seq LLL.prepare LLL.multiply) where
  tree := eval% lookupFor (numericInstructions (.seq LLL.prepare LLL.multiply)) matrixEntry
  size := eval% (numericInstructions (.seq LLL.prepare LLL.multiply)).length+1
  tested := by decide +kernel
  entry := by rfl

private theorem squareRaw (w : Window) {d W} (U V : Change d) (p : ℕ) (hp : 257<p) (pos : 0<d)
    (lim : LLL.limit p d d≤w.hi) (wu : ∀ i j, Rational.Width (U i j : ℚ) W)
    (wv : ∀ i j, Rational.Width (V i j : ℚ) W) (dot : 1+d*(2*W+1)≤(w.env 0).width)
    (wo : ∀ i j, Rational.Width (combine U V i j : ℚ) (w.env 0).width) :
    Top.PRule w (.seq LLL.prepare LLL.multiply) (LLL.owned p d d \ holes)
      [reg 160 d,reg 161 d,reg 164 p,change (LLL.uBase p d d) U,SlideMemory.basis (SizePass.baseU p d d) (intMatrixRat V)]
      [change (LLL.vBase p d d) (combine U V)] (29+SlideProduct.productFee d (width (intMatrixRat U)+width (intMatrixRat V))) := by
  apply protectP squareProof.tree squareProof.size squareProof.tested
  · intro u h
    rw [squareProof.entry]
    exact matrix_holds hp ((scalar_holds ..).mp h.1) ((scalar_holds ..).mp h.2.1) ((scalar_holds ..).mp h.2.2.1)
  intro u h
  have pre := Kern2.paidP (w := w) (SlideStraightCost.paid (SlideDescriptors.prepare p d d) (show _=some 29 from rfl))
    (fun a b => by obtain ⟨v,k,s,_⟩ := Kern.prepareP w p d d hp lim a b; exact ⟨v,k,s⟩)
  obtain ⟨v,k,st,paid,fr,desc⟩ := pre u ⟨(scalar_holds ..).mp h.1,(scalar_holds ..).mp h.2.1,(scalar_holds ..).mp h.2.2.1⟩
  have low : p≤SizePass.baseU p d d := by
    simp [SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have bound := numericalRoom p d d
  have data : Known [change (LLL.uBase p d d) U,SlideMemory.basis (SizePass.baseU p d d) (intMatrixRat V)] v := by
    apply transport _ fr h.2.2.2
    simp only [safe_cons,safe_nil,and_true]
    constructor <;> apply park_plane <;> intro i lo hi <;> simp [SlideDescriptors.bank] <;> omega
  let l := LLL.layout p d d hp (fun _ => none)
  have src : Represents (l.store (LLL.headers p d d) (SlideProduct.inputs U V)) v := by
    apply SlideArray.entry l _ _ v desc
    rintro ((g|s)|a) q hit
    · contradiction
    · cases s with
      | change i j =>
        obtain rfl : (V i j : ℚ)=q := Option.some.inj hit
        have adr : l.addr (.inl (.inr (.change i j)))=SizePass.baseU p d d+2*(i.val*d+j.val) := by
          simp [l,LLL.layout,SizePass.layout,Layout.banks,SizePass.extra,SizePass.offset,SizePass.baseU]; ring
        rw [adr]; exact (SlideWire.toPairs _ _ _ data.2.1) i j
      | _ => contradiction
    · cases a with
      | current i j => obtain rfl : (U i j : ℚ)=q := Option.some.inj hit; exact (SlideWire.toPairs _ _ _ data.1) j i
      | _ => contradiction
  obtain ⟨z,k',go,_,_⟩ := (InstallWindow.productPath hp U V pos lim (Kern.window_bits w) wu wv dot wo).run w le_rfl le_rfl v src
  obtain ⟨b,ref⟩ := SlideProduct.densePaid U V hp
  obtain ⟨z',k'',old,cost,frame,out⟩ := ref b.window b.fits_window v ⟨desc,data.1,data.2.1⟩
  obtain rfl := uniqueMemory go old
  obtain rfl := unique_steps go old
  exact ⟨z,k+k',st.seq go,Nat.add_le_add paid cost,(fr.mono (by intro i hi; exact Finset.mem_union_left _ hi)).trans frame,out,trivial⟩

theorem visitSquareKernel (w : Window) {d W} (U V : Change d) (fp ds p : ℕ) (hf : 257<fp) (hp : 257<p)
    (slots : fp+96≤w.hi) (dsSmall : ds<96) (dh : d<w.hi) (ph : p<w.hi) (pos : 0<d)
    (lim : LLL.limit p d d≤w.hi) (wu : ∀ i j, Rational.Width (U i j : ℚ) W)
    (wv : ∀ i j, Rational.Width (V i j : ℚ) W) (dot : 1+d*(2*W+1)≤(w.env 0).width)
    (wo : ∀ i j, Rational.Width (combine U V i j : ℚ) (w.env 0).width) :
    Top.PRule w (seqs [ConditionBank.code (SlideWorkspace.layout ds ds 11),LLL.multiply])
      (LLL.owned p d d \ holes) [reg 14 fp,field fp ds d,field fp ds d,field fp 11 p,
        change (LLL.uBase p d d) U,SlideMemory.basis (SizePass.baseU p d d) (intMatrixRat V)]
      [change (LLL.vBase p d d) (combine U V)] (38+(SlideProduct.productFee d (width (intMatrixRat U)+width (intMatrixRat V))+0)) := by
  have low : p≤SizePass.baseU p d d := by
    simp [SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have room := numericalRoom p d d
  intro u h
  obtain ⟨v,i,a,fee,fr,regs⟩ := glueBasic w fp ds ds 11 d d p hf slots dsSmall dsSmall (by decide) dh dh ph u
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,trivial⟩
  have keep : Known [change (LLL.uBase p d d) U,SlideMemory.basis (SizePass.baseU p d d) (intMatrixRat V)] v := by
    apply transport _ fr h.2.2.2.2
    simp only [safe_cons,safe_nil,and_true]
    constructor <;> apply park_plane <;> intro i lo hi <;> simp [basicWrites] <;> omega
  obtain ⟨z,k,b,paid,frame,out⟩ := squareRaw w U V p hp pos lim wu wv dot wo v ⟨regs.1,regs.2.1,regs.2.2.1,keep⟩
  have eq : Grid.Link.Equiv (.seq (ConditionBank.code (SlideWorkspace.basic ds ds 11)) (.seq LLL.prepare LLL.multiply))
      (seqs [ConditionBank.code (SlideWorkspace.layout ds ds 11),LLL.multiply]) := by
    change Grid.Link.Equiv _ (.seq (.seq _ LLL.prepare) (.seq _ .skip))
    intro pc
    simp only [Grid.Link.fragment_seq,Grid.Link.size_seq,Grid.Link.fragment_skip,List.append_nil,List.append_assoc,Nat.add_assoc,ConditionBank.code]
  refine ⟨z,_,Grid.Link.steps eq (a.seq b),by omega,(fr.mono ?_).trans frame,out⟩
  exact (by decide : basicWrites⊆Finset.Icc 10 256 \ holes).trans
    (fun _ h => Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
