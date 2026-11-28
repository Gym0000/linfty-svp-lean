import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedTail
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedVector
import LinftySVP.Layered.Impl.ReduceBasis.MVRankWork
import LinftySVP.Layered.Impl.ReduceBasis.MVFaceEntry
import LinftySVP.Layered.Impl.ReduceBasis.MVPointWidth
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumReads

/-! Uniform budgets for layer-step kernels: the rational read `getQ` from a
null or initialized base, the point meter `pointWidth`, and `dimensions`
(basis meter followed by the target-point meter) from the raw enumeration
entry to its priced entry `Face.Input`. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPreparedLayerParts
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps UniformPreparedScore UniformPreparedPick FasterSVP.GDD26 Preprocessing
set_option linter.unusedSimpArgs false

theorem pointWidthU {m} (x : Point m) (src dst : R) (p : ℕ)
    (sh : 67 ≤ src.val) (dh : 67 ≤ dst.val) (ne : src.val≠dst.val) (dim : dst.val≠rows.val) (P : Memory → Prop)
    (lit : ∀ u, P u → Literals u) (height : ∀ u, P u → u rows.val=(m : ℤ)) (ptr : ∀ u, P u → u src.val=(p : ℤ))
    (rep : ∀ u, P u → PointAt u p x) :
    Fragment (pointWidth src dst) (insert dst.val (locals 67)) P (fun u => u dst.val=(pwidth x : ℤ)) := by
  let D := insert dst.val (locals 67)
  let W := insert dst.val digitWrites
  let term (i : Fin m) : ℤ := ((x i).num.natAbs.size : ℤ)+(x i).den.size+1
  let sum (k : ℕ) : ℤ := 1+LLL.prefSum term k
  let I (k : ℕ) (a : Memory) := Literals a ∧ a src.val=(p : ℤ) ∧ PointAt a p x ∧ a dst.val=sum k
  have srcD : src.val∉D := by simp [D,ne,outside_reg src sh]
  have keepI {k a b} (h : I k a) {E : Finset ℕ} (e : E⊆D) (fr : SameOutside E a b) (nd : dst.val∉E) : I k b := by
    have f := fr.mono e
    have bw : D⊆locals 256 := by intro i hi; simp [D,locals] at hi ⊢; omega
    exact ⟨local_literals (f.mono bw) h.1,(f _ srcD).trans h.2.1,h.2.2.1.keep (by decide : 256 ≤ 257) (f.mono bw),
      (fr _ nd).trans h.2.2.2⟩
  have step (i : Fin m) : Fragment (seqs [getQ 63 src 61,bitLength 63 65,bitLength 64 66,
      block [.add dst dst 65,.add dst dst 66,inc dst]]) W
      (fun u => I i.val u ∧ u 61=(i.val : ℤ) ∧ u 62=((m-i.val : ℕ) : ℤ) ∧ u 45=1) (I (i.val+1)) := by
    let P0 (u : Memory) := I i.val u ∧ u 61=(i.val : ℤ) ∧ u 62=((m-i.val : ℕ) : ℤ) ∧ u 45=1
    let P1 (u : Memory) := I i.val u ∧ Rational.Pair u 63 (x i)
    let P2 (u : Memory) := P1 u ∧ u 65=((x i).num.natAbs.size : ℤ)
    let P3 (u : Memory) := P2 u ∧ u 66=((x i).den.size : ℤ)
    have s1 : Fragment (getQ 63 src 61) W P0 P1 := by
      have stored (u : Memory) (h : P0 u) : (p=0 ∧ x i=0) ∨ (257<p ∧ Rational.Pair u (p+2*i.val) (x i)) := by
        rcases h.1.2.2.1 with ⟨e0,x0⟩|⟨hp,cells⟩
        · exact Or.inl ⟨e0,by simp [x0]⟩
        · exact Or.inr ⟨hp,cells i⟩
      apply SlideCount.retain ((UniformVEnum.getQU 63 src 61 p i.val (x i) (by decide) (by decide) (by omega)).weaken
        (P' := P0) (fun u h => ⟨h.1.2.1,h.2.1,h.2.2.2,stored u h⟩) (fun _ => id))
        (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      intro a b h fr out
      exact ⟨keepI h.1 (by intro y hy; simp [D,pairWrites,locals] at hy ⊢; omega) fr (by
        simp [pairWrites,locals,show ctl=256 from rfl]; omega),out⟩
    have s2 : Fragment (bitLength 63 65) W P1 P2 := by
      have met := (SlideMemory.uniformPaid (SlideMeasure.bitMeter 63 65 (x i).num)).weaken
        (P' := P1) (fun _ h => ⟨h.1.1,h.2.num⟩) (fun _ => id)
      apply SlideCount.retain met (by intro y hy; simp [SlideMeasure.bitsWrites] at hy; simp [W,digitWrites,integerScratch]; omega)
      intro a b h fr out
      exact ⟨⟨keepI h.1 (by intro y hy; simp [SlideMeasure.bitsWrites] at hy; simp [D,locals]; omega) fr (by
        simp [SlideMeasure.bitsWrites,show ctl=256 from rfl]; omega),keepPair fr (by decide) (by decide) h.2⟩,out⟩
    have s3 : Fragment (bitLength 64 66) W P2 P3 := by
      have met := (SlideMemory.uniformPaid (SlideMeasure.bitMeter 64 66 ((x i).den : ℤ))).weaken
        (P' := P2) (fun _ h => ⟨h.1.1.1,h.1.2.den⟩) (fun _ => id)
      apply SlideCount.retain met (by intro y hy; simp [SlideMeasure.bitsWrites] at hy; simp [W,digitWrites,integerScratch]; omega)
      intro a b h fr out
      exact ⟨⟨⟨keepI h.1.1 (by intro y hy; simp [SlideMeasure.bitsWrites] at hy; simp [D,locals]; omega) fr (by
        simp [SlideMeasure.bitsWrites,show ctl=256 from rfl]; omega),keepPair fr (by decide) (by decide) h.1.2⟩,
        (fr 65 (by decide)).trans h.2⟩,by simpa using out⟩
    have s4 : Fragment (block [.add dst dst 65,.add dst dst 66,inc dst]) W P3 (I (i.val+1)) := by
      obtain ⟨d65,d66,d45⟩ : dst.val≠65 ∧ dst.val≠66 ∧ dst.val≠45 := by omega
      have core : Fragment (block [.add dst dst 65,.add dst dst 66,inc dst]) {dst.val} P3
          (fun u => u dst.val=sum (i.val+1)) := by
        apply Fragment.uniformBlock (det := by simp [inc,Named.Op.lower])
        · intro a b ha hb
          simp [inc,MV.one,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
            Finsupp.update_apply,ha.1.1.1.2.2.2,hb.1.1.1.2.2.2,ha.1.2,hb.1.2,ha.2,hb.2,ha.1.1.1.1.2.1,hb.1.1.1.1.2.1,
            d65,d66,d45,d65.symm,d66.symm,d45.symm]
        · intro u h
          refine ⟨evalBlock_frame (by simp [inc,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
          simp [inc,MV.one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1.1.1.2.2.2,h.1.2,h.2,
            h.1.1.1.1.2.1,d65,d66,d45,d65.symm,d66.symm,d45.symm,sum,LLL.sum_step,term]
          ring
      apply SlideCount.retain core (by simp [W])
      intro a b h fr out
      have f := fr
      have bw : ({dst.val} : Finset ℕ)⊆locals 256 := by simp [locals,show ctl=256 from rfl]; omega
      exact ⟨local_literals (f.mono bw) h.1.1.1.1,
        (f _ (by simp; omega)).trans h.1.1.1.2.1,
        h.1.1.1.2.2.1.keep (by decide : 256 ≤ 257) (f.mono bw),out⟩
    exact s1.seq (s2.seq (s3.seq (s4.seq (SlideSwitch.skip W _))))
  have loop := UniformSupport.times 61 62 rows _ m I W (by decide) (by decide) (by decide) (by decide)
    (by simp [W,digitWrites,pairWrites,integerScratch,locals,show ctl=256 from rfl]; omega)
    (by simp [W,digitWrites,pairWrites,integerScratch,locals,show ctl=256 from rfl]; omega)
    (by simp [W,digitWrites,pairWrites,integerScratch,locals,show ctl=256 from rfl]; omega)
    (fun j a b fr h => keepI h (by intro y hy; simp [cursors] at hy; simp [D,locals]; omega) fr (by
      simp [cursors,show ctl=256 from rfl]; omega)) step
  have init : Fragment (op (.const dst 1)) D P (fun u => I 0 u ∧ u rows.val=(m : ℤ) ∧ u 44=0 ∧ u 45=1) := by
    apply SlideCount.retain (SlideSwitch.literal {dst.val} dst 1 (by simp) P) (by simp [D])
    intro a b h fr out
    have bw : ({dst.val} : Finset ℕ)⊆locals 256 := by simp [locals,show ctl=256 from rfl]; omega
    have l := local_literals (fr.mono bw) (lit a h)
    exact ⟨⟨l,(fr _ (by simp; omega)).trans (ptr a h),(rep a h).keep (by decide : 256 ≤ 257) (fr.mono bw),
      by simpa [sum] using out⟩,(fr _ (by simp; exact fun e => dim e.symm)).trans (height a h),l.1,l.2.1⟩
  have path := init.seq ((SlideCount.retain loop (by
    intro y hy; simp [W,D,cursors,digitWrites,pairWrites,integerScratch,locals,show ctl=256 from rfl] at hy ⊢; omega)
    (fun _ _ _ _ h => h)).seq (SlideSwitch.skip D (I m)))
  exact (both path (fun u h => pointWidth_path x src dst p u sh dh ne dim (lit u h) (height u h) (ptr u h) (rep u h))).weaken
    (fun _ => id) (fun _ h => h.2)

/-! ### Basis meter for an arbitrary row stride -/

def WIn {m d} (B : Mat m d) (p s : ℕ) (a : Memory) : Prop := BasisAt B p s a ∧ Literals a ∧ a 67=3

theorem WIn.keep {m d B p s a b} {E : Finset ℕ} (h : @WIn m d B p s a) (fr : SameOutside E a b) (e : E⊆locals 153)
    (n67 : 67∉E) : WIn B p s b :=
  ⟨h.1.keep (by decide) (fr.mono e),local_literals (fr.mono e) h.2.1,(fr 67 n67).trans h.2.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPreparedLayerParts
