import LinftySVP.Layered.Impl.ReduceBasis.TopPublicDirect
import LinftySVP.Layered.Impl.ReduceBasis.KernCopy
import LinftySVP.Layered.Impl.ReduceBasis.SlideOracleFundingV2

/-! The numeric transactions of a round at the actual root layout, from the
public-window rules of lane ckern: `project` (`Kern.blockFrameGram`), `embed`
(`Kern.embedP`), `apply` (`Kern.applyFramePublic`) and the size-reduction
cores of every suffix pass and of the last pass (`Kern.suffixCorePublic`).
All window side conditions are discharged from the two public pages; only
explicit widths remain. The explicit counts are bounded by one polynomial. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26 Assembly
open SlideMemory (Slice Known Journal reg field scalar change)

/-! ### Explicit counts -/

/-- `project` at an `n × n` basis and a rank-`d` block (`Kern.blockFrameGram`). -/
def projectFee (n d W : ℕ) : ℕ :=
  copyCost n n+(9+(3+(3+(Kern.blockSteps n n d W+(3+(copyCost n d+0))))))

/-- `apply` at an `n × n` basis (`Kern.applyFramePublic`). -/
def applyFee (n W : ℕ) : ℕ :=
  39+(3+(3+(copyCost n n+(copyCost n n+((39+(Kern.applySteps n n W+0))+(copyCost n n+0))))))

/-- The four numeric transactions of one round. -/
def kernelFee (n d W : ℕ) : ℕ :=
  projectFee n d W+Kern.embedSteps n+applyFee n W+suffixFee n (Kern.coreSteps n W)

theorem kernelFee_eq (n d W : ℕ) : kernelFee n d W+50 =
    180*(W*d*n^2)+60*(W*d*n)+600*(W*n^3)+300*(W*n^2)+240*(d*n^2)+254*(d*n)+26*d+770*n^3+1136*n^2+283*n+432 := by
  simp only [kernelFee,projectFee,applyFee,suffixFee,copyCost,Kern.blockSteps,Kern.blockBodySteps,Kern.gramSteps,
    Kern.columnSteps,Kern.projSteps,Kern.coefSteps,Kern.axpySteps,Kern.binSteps,Kern.dotSteps,Kern.loopSteps,
    Kern.fillSteps,Kern.applySteps,Kern.embedSteps,Kern.embedLoopSteps,Kern.coreSteps,Kern.sizeSteps,
    Kern.cacheSteps,Kern.makeSteps,Kern.reduceSteps,Kern.descentSteps,Kern.stepSteps,Kern.roundedSteps]
  ring

/-- All numeric work of a round, with the 39 checked glue steps, the
selection test (8) and the loop test (3), is `O(n³·W)`. -/
theorem kernelFee_le {n d W : ℕ} (hd : d ≤ n) : kernelFee n d W+50 ≤ 2000*((n+1)^3*(W+1)) := by
  rw [kernelFee_eq]
  have e : 2000*((n+1)^3*(W+1)) =
      2000*(W*n^3)+6000*(W*n^2)+6000*(W*n)+2000*W+2000*n^3+6000*n^2+6000*n+2000 := by ring
  have a1 : W*d*n^2 ≤ W*n^3 := by
    calc W*d*n^2 = W*n^2*d := by ring
      _ ≤ W*n^2*n := Nat.mul_le_mul_left _ hd
      _ = W*n^3 := by ring
  have a2 : W*d*n ≤ W*n^2 := by
    calc W*d*n = W*n*d := by ring
      _ ≤ W*n*n := Nat.mul_le_mul_left _ hd
      _ = W*n^2 := by ring
  have a3 : d*n^2 ≤ n^3 := by
    calc d*n^2 ≤ n*n^2 := Nat.mul_le_mul_right _ hd
      _ = n^3 := by ring
  have a4 : d*n ≤ n^2 := by
    calc d*n ≤ n*n := Nat.mul_le_mul_right _ hd
      _ = n^2 := by ring
  rw [e]; omega

theorem finalFee_eq (n W : ℕ) : suffixFee n (Kern.coreSteps n W) =
    360*(W*n^3)+180*(W*n^2)+480*n^3+636*n^2+153*n+105 := by
  simp only [suffixFee,copyCost,Kern.gramSteps,Kern.columnSteps,Kern.projSteps,Kern.coefSteps,Kern.axpySteps,
    Kern.binSteps,Kern.dotSteps,Kern.loopSteps,Kern.coreSteps,Kern.sizeSteps,Kern.cacheSteps,Kern.makeSteps,
    Kern.reduceSteps,Kern.descentSteps,Kern.stepSteps,Kern.roundedSteps]
  ring

/-- The entry, the last pass and the halt fit `1000·(n+1)³·(W+1)`. -/
theorem finalFee_le (n W : ℕ) : enterSteps+suffixFee n (Kern.coreSteps n W)+2 ≤ 1000*((n+1)^3*(W+1)) := by
  rw [enterSteps_eq,finalFee_eq]
  have e : 1000*((n+1)^3*(W+1)) =
      1000*(W*n^3)+3000*(W*n^2)+3000*(W*n)+1000*W+1000*n^3+3000*n^2+3000*n+1000 := by ring
  rw [e]; omega

/-! ### Widths -/

theorem widths_mono {m W X Y : ℕ} (h : Kern.Widths m W X) (le : X ≤ Y) : Kern.Widths m W Y :=
  ⟨h.one,h.le.trans le,h.bin.trans le,h.dot.trans le,h.rnd.trans le⟩

theorem widths_window {a : Input} {A : RationalBasis a.n} {w : Window} (sz : sized w a 2 (wordsB A)) {m W : ℕ}
    (h : Kern.Widths m W (stdWidth a)) : Kern.Widths m W (w.env 0).width :=
  widths_mono h (stdBelow sz le_rfl)

theorem intWidth {z : ℤ} {W : ℕ} (h : bits z ≤ W) (one : 1 ≤ W) : Rational.Width (z : ℚ) W :=
  ⟨by simpa using h,by simpa using Kern.bits_one.trans_le one⟩

/-! ### The root layout -/

/-- The two public pages above the packet hold the root frame, its private
area and one more page. -/
theorem rootRoom {a : Input} {A : RationalBasis a.n} {w : Window} (sz : sized w a 2 (wordsB A)) :
    frameBase w a.n=w.ptr+2+2*(a.n*a.n) ∧
    workBase (frameBase w a.n) a.n=frameBase w a.n+101+a.n+6*(a.n*a.n) ∧
    105+15*a.n+18*(a.n*a.n) ≤ page a.n a.S ∧ frameBase w a.n+2*page a.n a.S ≤ w.hi := by
  have space := sz.1
  rw [BasisPacket.payload_length] at space
  have e := packetEnd w a.n
  have num := numericRoom (frameBase w a.n) a.n a.S
  have lll : LLL.limit (workBase (frameBase w a.n) a.n) a.n a.n=frameBase w a.n+105+15*a.n+18*(a.n*a.n) := by
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU
      SizePass.baseC Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG
    rw [rootWords]; ring
  have fpEq : frameBase w a.n=w.ptr+BasisPacket.length a.n+1 := rfl
  refine ⟨e.symm,rootWords _ _,by omega,by omega⟩

theorem lllLimit (p n : ℕ) : LLL.limit p n n=p+4+14*n+12*(n*n) := by
  unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU
    SizePass.baseC Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG
  ring

theorem blockLimit (p n r : ℕ) : SlideBlock.limit p n n r=p+4+4*n+4*(n*n)+2*(n*r) := by
  unfold SlideBlock.limit SlideBlock.target Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG
  ring

/-! ### The numeric transactions at the root layout -/

/-- **project** of round j: `Kern.blockFrameGram` at the root layout. -/
theorem projectAt {a : Input} {A : RationalBasis a.n} {w : Window} (sz : sized w a 2 (wordsB A)) (j : Fin a.n)
    {c : ColumnLayout a.n (a.n-j.val)} (hc : c=columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)) {W : ℕ}
    (wd : Kern.Widths a.n W (w.env 0).width) (G : Kern.GramWidth (rounds A j.val).out W) :
    PRule w (SlideMatrices.blockMatrix 0 1 2 6 18 19)
      (SlideMemory.blockArea c.fp c.work a.n a.n (a.n-j.val) c.projection)
      [reg 3 c.fp,field c.fp 0 a.n,field c.fp 1 a.n,field c.fp 2 c.packet,field c.fp 6 j.val,
        field c.fp 18 (a.n-j.val),field c.fp 19 c.projection,field c.fp 11 c.work,
        SlideMemory.basis c.packet (rounds A j.val).out]
      [SlideMemory.basis c.projection (C5.block (rounds A j.val).out j.val (a.n-j.val))]
      (projectFee a.n (a.n-j.val) W) := by
  obtain ⟨e1,e2,e3,e4⟩ := rootRoom sz
  generalize page a.n a.S = P at e3 e4
  have hi := w.above
  have cf : c.fp=frameBase w a.n := by subst hc; rfl
  have cw : c.work=workBase (frameBase w a.n) a.n := by subst hc; rfl
  have pHi := c.above; have pEnd := c.packetEnd; have fEnd := c.frameEnd
  have mEnd := c.projectEnd; have rEnd := c.recordEnd; have zEnd := c.coeffEnd
  have eEnd := c.embedEnd; have cEnd := c.matrixEnd
  have bl := blockLimit c.work a.n (a.n-j.val)
  have dn : a.n*(a.n-j.val) ≤ a.n*a.n := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have jn := j.isLt
  have inputBuffer : SlideMemory.Buffer c.fp c.work c.packet (2*(a.n*a.n)) := ⟨⟨pHi,Or.inl pEnd⟩,by omega⟩
  have projBuffer : SlideMemory.Buffer c.fp c.work c.projection (2*(a.n*(a.n-j.val))) :=
    ⟨⟨by omega,Or.inr fEnd⟩,by omega⟩
  exact Kern.blockFrameGram w _ c.fp c.work c.packet c.projection 2 6 18 19 j.val (a.n-j.val) W (by omega)
    (by omega) inputBuffer projBuffer (by decide) (by decide) (by decide) (by decide) wd G (by omega) (by omega)
    (by omega) (by omega) (by omega)

/-- The size-reduction core of the suffix pass of round j. -/
theorem suffixAt {a : Input} {A : RationalBasis a.n} {w : Window} (sz : sized w a 2 (wordsB A)) (j : Fin a.n)
    {W : ℕ} (wd : Kern.Widths a.n W (w.env 0).width) (S : Kern.SizeWidth (lifted (rounds A j.val).out j) j.val W) :
    SuffixCore w (lifted (rounds A j.val).out j) (frameBase w a.n) (workBase (frameBase w a.n) a.n) 6 j.val
      (Kern.coreSteps a.n W) := by
  obtain ⟨e1,e2,e3,e4⟩ := rootRoom sz
  generalize page a.n a.S = P at e3 e4
  have hi := w.above
  have ll := lllLimit (workBase (frameBase w a.n) a.n) a.n
  have jn := j.isLt
  exact Kern.suffixCorePublic w _ _ _ 6 j.val W (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) wd S

/-- The size-reduction core of the last cut-0 pass. -/
theorem finalAt {a : Input} {A : RationalBasis a.n} {w : Window} (sz : sized w a 2 (wordsB A))
    {W : ℕ} (wd : Kern.Widths a.n W (w.env 0).width) (S : Kern.SizeWidth (rounds A a.n).out 0 W) :
    SuffixCore w (rounds A a.n).out (frameBase w a.n) (workBase (frameBase w a.n) a.n) 40 0 (Kern.coreSteps a.n W) := by
  obtain ⟨e1,e2,e3,e4⟩ := rootRoom sz
  generalize page a.n a.S = P at e3 e4
  have hi := w.above
  have ll := lllLimit (workBase (frameBase w a.n) a.n) a.n
  exact Kern.suffixCorePublic w _ _ _ 40 0 W (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) wd S

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
