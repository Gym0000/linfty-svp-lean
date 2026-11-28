import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowMeterFrames
import LinftySVP.Layered.Impl.ReduceBasis.Kern2Support
import LinftySVP.Layered.Impl.ReduceBasis.SlideChangeKernelFee

/-! The install product reads the current change and the row-major embedded
factor. No basis or other workspace plane is required at entry. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (Known params reg change basis)
open Kern

theorem productPath {p d T X W : ℕ} (hp : 257 < p) (U R : Change d) (hd : 0 < d)
    (lim : LLL.limit p d d ≤ T) (addr : T.size ≤ X)
    (wu : ∀ i j, Rational.Width (U i j : ℚ) W) (wr : ∀ i j, Rational.Width (R i j : ℚ) W)
    (dot : 1+d*(2*W+1) ≤ X) (out : ∀ i j, Rational.Width (combine U R i j : ℚ) X) :
    let l := LLL.layout p d d hp (fun _ => none)
    BRow T X l (LLL.headers p d d) LLL.multiply (SlideProduct.inputs U R) (SlideProduct.output U R)
      (loopSteps d (loopSteps d (dotSteps d W))) := by
  intro l
  let plane := LLL.vPlane d d
  let f (i j : Fin d) := (combine U R i j : ℚ)
  let h := LLL.headers p d d
  let s := (LLL.Shape.initial p d d).static
  have E := lllEnv (hp := hp) (bg := fun _ => none) hd lim addr
  have cap := lim
  unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU
    SizePass.baseC Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at cap
  apply tabulateB plane l h Gram.cols SizePass.rankRows (SlideProduct.inputs U R) f LLL.multiplyEntry
    s.rank ⟨rfl,rfl⟩ (fun _ => ⟨rfl,rfl,rfl⟩) (by omega) (by omega) (by omega) addr
  intro j i g
  let sh := (s.counter Gram.cols (by decide) (by decide) (by decide) (by decide) d j.val).counter
    SizePass.rankRows (by decide) (by decide) (by decide) (by decide) d i.val
  let hh := SizePass.rankRows.env (Gram.cols.env h d j.val) d i.val
  have ri : hh 20=some (i.val : ℤ) := rfl
  have cj : hh 16=some (j.val : ℤ) := rfl
  have E' := (E.counter Gram.cols (by omega) j.isLt.le).counter SizePass.rankRows (by omega) i.isLt.le
  have left (k : Fin d) : g (.inr (.current i k))=some (U i k : ℚ) := by
    rw [show g (.inr (.current i k))=_ from plane.off _ _ _ _ (by intros; simp [plane,LLL.vPlane])]
    rfl
  have right (k : Fin d) : g (.inl (.inr (.change k j)))=some (R k j : ℚ) := by
    rw [show g (.inl (.inr (.change k j)))=_ from plane.off _ _ _ _ (by intros; simp [plane,LLL.vPlane])]
    rfl
  have sq : d*(2*d)=2*(d*d) := by ring
  have tv : LLL.uBase p d d+2*i.val+d*(2*d)+2 ≤ T := by
    unfold LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC Gram.limit Gram.baseT
      Gram.baseQ Gram.baseV Gram.baseS Gram.baseG
    omega
  have tu : SizePass.baseU p d d+2*j.val+d*(2*d)+2 ≤ T := by
    unfold SizePass.baseU SizePass.baseC Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG
    omega
  have val : (fun k => (U i k : ℚ)) ⬝ᵥ (fun k => (R k j : ℚ))=f i j := by
    simp [f,combine,Matrix.mul_apply,dotProduct]
  exact val ▸ dotB (a := g) (W := W) E' 1 sh.rank (sh.uView ri) (sh.rView cj) (sh.vAt ri cj)
    (fun k => (U i k : ℚ)) (fun k => (R k j : ℚ)) left right (wu i) (fun k => wr k j) tv tu dot (val ▸ out i j)

theorem descSlotsP (w : Window) (fp ms ds m d p : ℕ) (hf : 257 < fp) (hp : 257 < p)
    (fm : fp+ms < w.hi) (fd : fp+ds < w.hi) (fc : fp+11 < w.hi)
    (mh : m < w.hi) (dh : d < w.hi) (ph : p < w.hi) (lim : LLL.limit p m d ≤ w.hi) :
    Top.PFrag w (SlideWorkspace.layout ms ds 11) SlideDescriptors.bank (Known (params fp ms ds 11 m d p))
      (SlideDescriptors.Described p m d) 39 := by
  have first := basicLoadsP w fp ms ds 11 m d p hf fm fd fc mh dh ph
  have basic : Top.PFrag w (SlideWorkspace.basic ms ds 11) SlideDescriptors.bank
      (Known (params fp ms ds 11 m d p)) (SlideDescriptors.Basic p m d) 9 :=
    first.weaken (fun _ h => h) (fun _ _ _ _ h =>
      ⟨(SlideMemory.scalar_holds ..).mp h.1,(SlideMemory.scalar_holds ..).mp h.2.1,
       (SlideMemory.scalar_holds ..).mp h.2.2.1⟩)
      (by intro i hi; simp [SlideDescriptors.bank] at *; omega) le_rfl
  exact basic.seq (Kern.prepareP w p m d hp lim)

theorem productLayoutP (w : Window) (fp ds d p : ℕ) (hf : 257 < fp) (hp : 257 < p)
    (fd : fp+ds < w.hi) (fc : fp+11 < w.hi) (dh : d < w.hi) (ph : p < w.hi)
    (lim : LLL.limit p d d ≤ w.hi) :
    Top.PRule w (SlideWorkspace.layout ds ds 11) SlideDescriptors.bank (params fp ds ds 11 d d p)
      [reg 194 (LLL.uBase p d d),reg 172 (SizePass.baseU p d d),reg 195 (LLL.vBase p d d)] 39 :=
  (descSlotsP w fp ds ds d d p hf hp fd fd fc dh dh ph lim).weaken (fun _ h => h)
    (fun _ _ _ _ h => ⟨(SlideMemory.scalar_holds ..).mpr (h 34 _ rfl),
      (SlideMemory.scalar_holds ..).mpr (h 12 _ rfl),(SlideMemory.scalar_holds ..).mpr (h 35 _ rfl),trivial⟩)
    (fun _ h => h) le_rfl

theorem productKernelP (w : Window) {d} (U R : Change d) (fp ds p W : ℕ) (hf : 257 < fp) (hp : 257 < p)
    (fd : fp+ds < w.hi) (fc : fp+11 < w.hi) (dh : d < w.hi) (ph : p < w.hi)
    (hd : 0 < d) (lim : LLL.limit p d d ≤ w.hi)
    (wu : ∀ i j, Rational.Width (U i j : ℚ) W) (wr : ∀ i j, Rational.Width (R i j : ℚ) W)
    (dot : 1+d*(2*W+1) ≤ (w.env 0).width)
    (out : ∀ i j, Rational.Width (combine U R i j : ℚ) (w.env 0).width) :
    Top.PRule w (seqs [SlideWorkspace.layout ds ds 11,LLL.multiply]) (LLL.owned p d d)
      (params fp ds ds 11 d d p++[change (LLL.uBase p d d) U,basis (SizePass.baseU p d d) (intMatrixRat R)])
      [change (LLL.vBase p d d) (combine U R)] (38+(SlideProduct.productFee d (width (intMatrixRat U)+width (intMatrixRat R))+0)) := by
  apply Kern2.paidP (SlideMemory.paidProductKernel U R fp ds p hf hp)
  intro u hu
  let data := [change (LLL.uBase p d d) U,basis (SizePass.baseU p d d) (intMatrixRat R)]
  obtain ⟨h,words⟩ := (SlideMemory.known_append _ data u).mp hu
  obtain ⟨v,k,st,_,fr,desc⟩ := descSlotsP w fp ds ds d d p hf hp fd fd fc dh dh ph lim u h
  have pb : p ≤ SizePass.baseU p d d := by
    simp [SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have ba : SizePass.baseU p d d ≤ LLL.uBase p d d := by simp [LLL.uBase,SizePass.limit,SizePass.baseR]; omega
  have safe : SlideMemory.Safe SlideDescriptors.bank data := by
    simp only [data,SlideMemory.safe_cons,SlideMemory.safe_nil,and_true]
    constructor <;> apply SlideMemory.park_plane <;> intro i lo hi <;> simp [SlideDescriptors.bank] <;> omega
  have parked := SlideMemory.transport safe fr words
  let l := LLL.layout p d d hp (fun _ => none)
  have src : Represents (l.store (LLL.headers p d d) (SlideProduct.inputs U R)) v := by
    apply SlideArray.entry l _ _ v desc
    rintro ((g|s)|a) q hit
    · contradiction
    · cases s with
      | change i j =>
        obtain rfl : (R i j : ℚ)=q := Option.some.inj hit
        have addr : l.addr (.inl (.inr (.change i j)))=SizePass.baseU p d d+2*(i.val*d+j.val) := by
          simp [l,LLL.layout,SizePass.layout,Layout.banks,SizePass.extra,SizePass.offset,SizePass.baseU]; ring
        rw [addr]; exact (SlideWire.toPairs _ _ _ parked.2.1) i j
      | _ => contradiction
    · cases a with
      | current i j => obtain rfl : (U i j : ℚ)=q := Option.some.inj hit; exact (SlideWire.toPairs _ _ _ parked.1) j i
      | _ => contradiction
  have run := productPath hp U R hd lim (window_bits w) wu wr dot out
  obtain ⟨z,k',more,_,_⟩ := run.run w le_rfl le_rfl v src
  exact ⟨z,k+(k'+0),st.seq (more.seq (Steps.skip w z))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
