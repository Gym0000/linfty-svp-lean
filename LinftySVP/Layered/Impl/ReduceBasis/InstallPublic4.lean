import LinftySVP.Layered.Impl.ReduceBasis.InstallPublic3

/-! The install caller with the write sets of the individual instructions.
The layout retains register 3 and publishes its copied basis. The child
frame reads register 151 only after its initial cursor load. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (Slice Known Journal reg field scalar change basis)

def copyPlaneArea4 (fp dst n : ℕ) : Finset ℕ :=
  SlideCopy.area dst n ∪ {152,153,155,161,164,166,fp+48}

def childLayoutArea4 (fp cp m d : ℕ) : Finset ℕ :=
  copyPlaneArea4 fp (cp+96) (2*(m*d)) ∪
    {fp+26,fp+27,fp+28,fp+29,fp+30,fp+31,fp+32,fp+36,fp+37,fp+38}

macro "install4_bounds" : tactic => `(tactic|
  (simp only [copyPlaneArea4,childLayoutArea4,SlideCopy.area,SlideCopy.ctr,SlideCount.scratch,
    Port.reg,show ctl=256 from rfl,SlideMemory.copyWrites,SlideMemory.fieldWrites,SlideDescriptors.bank,
    SlideCalls.rows,suffixRank,projection,childBasis,childChange,childCoeff,childOut,childDesc,
    childData,childScratch,historyCount,blockLen,childBasisVal,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at * <;>
    norm_num at * <;> omega))
macro "install4_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (SlideMemory.park_scalar ..).mpr; install4_bounds)
    | (apply SlideMemory.park_plane; intro _ _ _; install4_bounds)
    | (apply SlideMemory.parkCoeff; intro _ _ _; install4_bounds)))
macro "install4_writes" : tactic => `(tactic| (intro i h; install4_bounds))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advanceP $t; (· install4_reads); (· install4_writes)))
theorem copyPlaneExactP (w : Window) {m d} (A : Mat m d) (fp ms ds ss ts src dst : ℕ) (hf : 257<fp) (hs : 257<src)
    (hd : 257<dst) (apart : src+2*(m*d) ≤ fp+48 ∨ fp+48<src) (si : ss≠48) (di : ts≠48)
    (sep : dst ≤ src ∨ src+2*(m*d) ≤ dst) (slots : fp+50<w.hi) (hms : ms<50) (hds : ds<50)
    (hss : ss<50) (hts : ts<50) (mb : m<w.hi) (db : d<w.hi)
    (srcEnd : src+2*(m*d) ≤ w.hi) (dstEnd : dst+2*(m*d) ≤ w.hi) (srcLt : src<w.hi) (dstLt : dst<w.hi)
    (wide : ∀ i, bits (SlideWire.word A i) ≤ (w.env 0).width) :
    PRule w (SlideMatrices.copyMat ms ds ss ts) (copyPlaneArea4 fp dst (2*(m*d)))
      [reg 3 fp,field fp ms m,field fp ds d,field fp ss src,field fp ts dst,basis src A] [basis dst A]
      (11+(3+(3+(3+((2+(2*(m*d)*(4+6)+3))+0))))) := by
  apply beginP
  adv (PFrag.weaken (twoWordsP w fp 48 ms ds m d hf (by omega) (by omega) (by omega) mb db (by omega))
    (P' := Known [reg 3 fp,field fp ms m,field fp ds d]) (Q' := Known [field fp 48 (2*(m*d))])
    (fun _ h => h) (fun _ _ _ _ h => by rw [two_mul]; exact h) (fun _ h => h) le_rfl)
  adv (loadP w fp 48 (2*(m*d)) 161 hf (by omega) (by omega))
  adv (loadP w fp ss src 164 hf (by omega) (by omega))
  adv (loadP w fp ts dst 166 hf (by omega) (by omega))
  have cr : PRule w SlideCopy.code (SlideCopy.area dst (2*(m*d)))
      [reg 161 (2*(m*d)),reg 164 src,reg 166 dst,basis src A] [basis dst A] (2+(2*(m*d)*(4+6)+3)) :=
    copyRuleP w (SlideWire.word A) src dst (by omega) hs hd sep srcEnd dstEnd wide
  adv cr
  exact finishP (by install4_reads)

set_option maxHeartbeats 1400000 in
theorem childLayoutExactP (w : Window) (fp cp insTop : ℕ) (m d : ℕ) (B : Mat m d)
    (src : ℕ) (hf : 257<fp) (hspace : fp+96 ≤ cp) (hfpw : fp+96 < w.hi) (high : 256<w.hi)
    (ins : insTop ≤ w.hi)
    (hins : cp+96+2*(m*d)+2*(d*d)+d ≤ insTop)
    (hall : cp+96+2*(m*d)+2*(d*d)+d+2*(d*d) < w.hi)
    (hsize : 2*m+1 < w.hi) (hmm1 : (m+m)+1 < w.hi) (hprod : ((m+m)+1)*d < w.hi)
    (hsrc : src+2*(m*d) ≤ w.hi) (hsrcHigh : 257 < src) (hcpHigh : 257 < cp)
    (hapart : fp+48 < src) (hsep : src+2*(m*d) ≤ cp+96) (hm : m<w.hi) (hd : d<w.hi)
    (wideB : ∀ i, bits (SlideWire.word B i) ≤ (w.env 0).width) :
    PRule w childLayout (childLayoutArea4 fp cp m d)
      [reg 3 fp,field fp 0 m,field fp 18 d,field fp 11 cp,field fp 35 0,field fp projection src,basis src B]
      [field fp 26 (childBasisVal cp),field fp 27 (childChangeVal cp m d),
        field fp 28 (childCoeffVal cp m d),field fp 29 (childOutVal cp m d),
        field fp 30 (childDescVal cp m d),field fp 31 (childDescVal cp m d),
        field fp 32 (childDescVal cp m d),basis (childBasisVal cp) B]
      (childLayoutFee m d) := by
  unfold childLayout
  apply beginP
  refine PFrag.fee (f := childLayoutFee m d) ?_ (by simp)
  adv (offsetP w fp 26 11 cp 96 hf (by omega) (by omega) (by omega))
  adv (twoWordsP w fp 36 0 18 m d hf (by omega) (by omega) (by omega) hm hd (by omega))
  adv (addSlotP w fp 27 26 36 (cp+96) (m*d+m*d) hf (by omega) (by omega) (by omega) (by omega))
  adv (twoWordsP w fp 37 18 18 d d hf (by omega) (by omega) (by omega) hd hd (by omega))
  adv (addSlotP w fp 28 27 37 (cp+96+(m*d+m*d)) (d*d+d*d) hf (by omega) (by omega) (by omega) (by omega))
  adv (addSlotP w fp 29 28 18 (cp+96+(m*d+m*d)+(d*d+d*d)) d hf (by omega) (by omega) (by omega) (by omega))
  adv (addSlotP w fp 30 29 37 (cp+96+(m*d+m*d)+(d*d+d*d)+d) (d*d+d*d) hf (by omega) (by omega) (by omega) (by omega))
  adv (setP w fp 38 5 hf (by omega) (by omega))
  adv (mulSlotZeroP w fp 38 35 38 5 hf high (by omega) (by omega) (by omega) (by omega))
  adv (addSlotZeroP w fp 31 30 38 (cp+96+(m*d+m*d)+(d*d+d*d)+d+(d*d+d*d)) hf (by omega) (by omega) (by omega)
      (by omega))
  adv (addSlotP w fp 38 0 0 m m hf (by omega) (by omega) (by omega) (by omega))
  adv (offsetP w fp 38 38 (m+m) 1 hf (by omega) (by omega) hmm1)
  adv (mulSlotP w fp 38 38 18 ((m+m)+1) d hf high (by omega) (by omega) (by omega) (by omega) (by omega) hprod)
  adv (mulSlotZeroP w fp 38 35 38 (((m+m)+1)*d) hf high (by omega) (by omega) (by omega) (by omega))
  adv (addSlotZeroP w fp 32 31 38 (cp+96+(m*d+m*d)+(d*d+d*d)+d+(d*d+d*d)) hf (by omega) (by omega) (by omega)
      (by omega))
  adv (copyPlaneExactP w B fp SlideCalls.rows suffixRank projection childBasis src (cp+96) hf
      hsrcHigh (by omega) (Or.inr hapart) (by decide) (by decide) (Or.inr hsep) (by omega) (by decide) (by decide)
      (by decide) (by decide) hm hd hsrc (by omega) (by omega) (by omega) wideB)
  exact finishP (by install4_reads)

/-- The cursor load initializes register 151, so it is not an entry need. -/
def childFrameNeeds4 (fp cp : ℕ) (values : ℕ → ℕ) : List Slice :=
  [reg 3 fp,field fp 11 cp,field fp 0 (values 0),field fp 18 (values 18),field fp 26 (values 26),
    field fp 27 (values 27),field fp 28 (values 28),field fp 34 (values 34),field fp 40 (values 40),
    field fp 29 (values 29),field fp 32 (values 32),field fp 30 (values 30),field fp 31 (values 31)]

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply advanceP $t; (· iframe_reads); (· iframe_writes)))
theorem childFrameExactP (w : Window) (fp cp : ℕ) (values : ℕ → ℕ) (hf : 257<fp) (sep : fp+96 ≤ cp)
    (high : 256<w.hi) (hcp : cp+96 ≤ w.hi)
    (hvals : ∀ f ∈ frameFields, values f.2 < w.hi)
    (hfps : ∀ f ∈ frameFields, fp+f.2 < w.hi) :
    PRule w (seqs childFrameTexts) (childFrameArea cp)
      (childFrameNeeds4 fp cp values) (childFrameGives cp values) childFrameFee := by
  apply beginP
  unfold childFrameTexts Marshal.startTexts seqs
  rw [childFramePasses_eq]
  adv₂ (loadP w fp 11 cp 151 hf (by omega) (by omega))
  adv₂ (childFieldsP w fp cp values hf sep high hcp hvals hfps)
  adv₂ (loadP w fp 11 cp 3 hf (by omega) (by omega))
  exact finishP (by iframe_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
