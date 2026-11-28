import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitOpenV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueInit
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShellBasic
import LinftySVP.Layered.Impl.ReduceBasis.MVExactGluePlanes

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open private setIn from LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueInit
open private stage_small from LinftySVP.Layered.Impl.ReduceBasis.MVExactSmallOracleV4
open private ask_enter from LinftySVP.Layered.Impl.ReduceBasis.MVExactSmallAskV4

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· glue_read_fields); (· intro i h; simp [smallSetupWrites] at *; omega)))
private theorem stageIn {m d} (w : Window) (D : Mat m d) (fp cur src : ℕ) (hf : 257<fp)
    (fresh : fp+96≤cur) (buf : Buffer fp cur src (2*(m*d)))
    (mh : m<w.hi) (dh : d<w.hi) (room : askWork cur m d<w.hi) :
    Top.PRule w (code (seqs smallSetupParts)) (smallSetupWrites fp)
      (smallQueryInput D fp cur src) (directAskArgs D fp cur src) 55 := by
  have cap : cur+5+(2*(m*d)+d)<w.hi := room
  have raw : Top.PRule w (code (seqs smallSetupParts)) (smallSetupWrites fp)
      [reg 14 fp,field fp 0 m,field fp 55 d,field fp 11 cur] (smallReady fp cur m d) 55 := by
    change Top.PRule w (seqs (smallSetupParts.map code)) _ _ _ _
    apply Top.beginP
    refine Top.PFrag.fee (f := 6+(6+(8+(11+(10+(10+(4+0))))))) ?_ (by decide)
    adv₂ (glueMove w fp 76 11 cur hf (by omega) (by omega) (Top.abBelow (by omega)))
    adv₂ (glueMove w fp 14 11 cur hf (by omega) (by omega) (Top.abBelow (by omega)))
    adv₂ (visitOffsetIn w fp 15 11 cur 5 hf (by omega) (by omega) (by omega))
    adv₂ (glueTwo w fp 71 0 55 m d hf (by omega) (by omega) (by omega) mh dh (by omega))
    adv₂ (glueFieldArithmetic w false fp 71 71 55 (2*(m*d)) d hf (by omega) (by omega)
      (by omega) (by omega) dh (by change 2*(m*d)+d<w.hi; omega))
    adv₂ (glueFieldArithmetic w false fp 11 15 71 (cur+5) (2*(m*d)+d) hf (by omega) (by omega)
      (by omega) (by omega) (by omega) cap)
    adv₂ (setIn w fp 16 0 hf (by omega) (by omega))
    exact Top.finishP (by unfold smallReady; glue_read_fields)
  apply ShortPage.recoverPaid (stage_small D fp cur src hf fresh buf)
  intro u h
  have vals : Known [reg 14 fp,field fp 0 m,field fp 55 d,field fp 11 cur] u := by
    apply known_of_subset _ h
    intro x hx
    simp only [smallQueryInput,initialControls,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *
    tauto
  obtain ⟨z,k,st,_⟩ := raw u vals
  exact ⟨z,k,st⟩

set_option hygiene false in local macro "adv₃ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· unfold initialControls; glue_read_fields); (· intro i h; simp [saveWrites] at *; omega)))
private theorem saveIn (w : Window) (fp : ℕ) (hf : 257<fp) (room : fp+96≤w.hi) :
    Top.PRule w (code (seqs (saves 88))) (saveWrites fp) (initialControls fp) (askSaved fp) 18 := by
  change Top.PRule w (seqs [writeParent 88 15,writeParent 89 16,writeParent 90 17,
    writeParent 91 18,writeParent 92 19,writeParent 93 24]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+(3+(3+(3+0)))))) ?_ (by decide)
  adv₃ (write_parent_in w fp 88 0 15 (by decide) hf (by omega) (Nat.zero_le _))
  adv₃ (write_parent_in w fp 89 0 16 (by decide) hf (by omega) (Nat.zero_le _))
  adv₃ (write_parent_in w fp 90 0 17 (by decide) hf (by omega) (Nat.zero_le _))
  adv₃ (write_parent_in w fp 91 0 18 (by decide) hf (by omega) (Nat.zero_le _))
  adv₃ (write_parent_in w fp 92 0 19 (by decide) hf (by omega) (Nat.zero_le _))
  adv₃ (write_parent_in w fp 93 0 24 (by decide) hf (by omega) (Nat.zero_le _))
  exact Top.finishP (by unfold askSaved; glue_read_fields)

private theorem enterIn (w : Window) (fp rp dst work m d : ℕ) (hf : 257<fp)
    (frame : fp<w.hi) (rh : rp<w.hi) (_dh : dst<w.hi) (mh : m<w.hi)
    (twice : 2*d<w.hi) (room : work+2*(m*d)<w.hi) :
    Top.PRule w (code (block SlideAsk.enterOps)) askEnterWrites
      [reg 14 fp,reg 140 rp,reg 15 dst,reg 16 work,reg 17 m,reg 18 d]
      (physicalCallWords fp rp dst work m d++SlideAsk.rankRegs work m d) 12 := by
  apply ShortPage.recoverPaid (SlideStraightCost.paid (ask_enter fp rp dst work m d) rfl)
  intro u h
  simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
  obtain ⟨a,b,c,e,f,g⟩ := h
  have prod : m*(d+d)=2*(m*d) := by ring
  let os : Ops := [.const 150 0,.add 19 14 150,.add 14 140 150,.add 160 17 150,.add 161 18 150,
    .add 162 18 18,.add 164 16 150,.const 165 0,.const 166 0,.const 167 0,
    .mul 168 17 162,.add 168 16 168]
  apply glueLinear (os := os) rfl
  simp [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
    Op.eval,Finsupp.update_apply,a,b,e,f,g]
  (repeat' apply And.intro) <;> first
    | omega
    | exact Top.abBelow (by omega)
    | exact Top.bitsBelow (by omega)

local macro "tight_bounds" : tactic => `(tactic|
  (simp only [saveWrites,askEnterWrites,askPreparedWrites,planeWrites,copySlotWrites,SlideCopy.area,SlideCount.scratch,
    SlideCopy.ctr,Port.reg,Face.bankArea,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,
    show ctl=256 from rfl] at * <;> omega))
local macro "tight_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; tight_bounds)
    | (apply park_plane; intro i lo hi; tight_bounds)))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· unfold directAskArgs initialControls; tight_reads); (· intro i h; tight_bounds)))
/-- Prepare the two physical copies and save the six low registers at the parent's slots 88–93. -/
private theorem askHeadIn {m d} (D : Mat m d) (win : Window) (fp cur src : ℕ) (hf : 257<fp)
    (fresh : fp+96 ≤ cur) (fromD : Buffer fp cur src (2*(m*d)))
    (mh : m<win.hi) (dh : 2*d<win.hi) (room : askWork cur m d+2*(m*d)<win.hi)
    (wide : ∀ i, bits (SlideWire.word D i) ≤ (win.env 0).width) :
    Top.PRule win (code (seqs (SlideAsk.prepareTexts 0 55 20))) (askPreparedWrites fp cur m d)
      (directAskArgs D fp cur src) (directAskReady D fp cur) (askSetupCost m d) := by
  let dst := cur+5
  let basisPtr := dst+d
  let w := askWork cur m d
  have sh := fromD.high
  have se := fromD.ending
  have sf : src+2*(m*d) ≤ fp ∨ fp+96 ≤ src := fromD.separated
  have endB : basisPtr+2*(m*d)=w := by (try dsimp [w,basisPtr,dst,askWork]); omega
  change Top.PRule win (seqs [code (SlideWorkspace.move 52 15),code (SlideWorkspace.addSlot 51 15 55),
    code (SlideMatrices.copyMat 0 55 20 51),code (SlideMatrices.copyMat 0 55 20 11),
    code (seqs (saves 88)),readParent 14 140,readParent 52 15,readParent 11 16,
    readParent 0 17,readParent 55 18,code (block SlideAsk.enterOps)]) _ _ _ _
  apply Top.beginP
  adv (glueMove win fp 52 15 dst hf (by omega) (by omega) (Top.abBelow (by dsimp [dst]; omega)))
  adv (glueFieldArithmetic win false fp 51 15 55 dst d hf (by omega) (by omega) (by omega) (by dsimp [dst]; omega) (by omega) (by change dst+d<win.hi; dsimp [dst]; omega))
  apply Top.advanceP (gluePlane win D fp 0 55 20 51 src basisPtr hf sh (by omega) (by omega)
    (by decide) (by decide) (Or.inr (by (try dsimp [w,basisPtr,dst,askWork]); omega))
    (by omega) (by decide) (by decide) (by decide) (by decide) mh (by omega) (by omega) (by (try dsimp [w,basisPtr,dst,askWork]); omega) wide)
  · unfold directAskArgs initialControls; tight_reads
  · intro i h; change basisPtr+2*(m*d)=askWork cur m d at endB; tight_bounds
  apply Top.advanceP (gluePlane win D fp 0 55 20 11 src w hf sh (by omega) (by omega)
    (by decide) (by decide) (Or.inr (by (try dsimp [w,basisPtr,dst,askWork]); omega))
    (by omega) (by decide) (by decide) (by decide) (by decide) mh (by omega) (by omega) (by (try dsimp [w,basisPtr,dst,askWork]); omega) wide)
  · unfold directAskArgs initialControls; tight_reads
  · intro i h; change basisPtr+2*(m*d)=askWork cur m d at endB; dsimp only [w] at h; tight_bounds
  adv (saveIn win fp hf (by omega))
  adv (read_parent_in win fp 14 cur 140 hf (by omega) (Top.bitsBelow (by omega)))
  adv (read_parent_in win fp 52 dst 15 hf (by omega) (Top.bitsBelow (by (try dsimp only [w,dst,askWork]); omega)))
  adv (read_parent_in win fp 11 w 16 hf (by omega) (Top.bitsBelow (by (try dsimp only [w,dst,askWork]); omega)))
  adv (read_parent_in win fp 0 m 17 hf (by omega) (Top.bitsBelow (by omega)))
  adv (read_parent_in win fp 55 d 18 hf (by omega) (Top.bitsBelow (by omega)))
  adv (enterIn win fp cur dst w m d hf (by omega) (by omega) (by dsimp only [dst]; omega) mh dh room)
  exact Top.finishP (by unfold directAskReady physicalCallWords askSaved SlideAsk.rankRegs; tight_reads)

/-- The small arm reaches the real basic-call frame in the original iteration's window. -/
theorem shell_small_prepare {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let fp := p+2*m*d
    let D := visitDual B j
    let cur := visitWork p B j
    let src := (visitPlanesAt p B j).dual
    ExecutesIn w smallPrepareText (Known (smallVisitArgs D fp cur src (visitOldOps B j) (visitOldPeak B j))) := by
  intro fp D cur src
  let r := d-j
  let q := askWork cur m r
  have hf : 257<fp := by dsimp only [fp]; omega
  have buf := visit_buffer p B hp hj
  obtain ⟨f,n,_,_⟩ := visit_frame_room p B hp ad hj
  have fresh : fp+96 ≤ cur := by change fp+96 ≤ visitNode p B j at f; change visitNode p B j+3 ≤ cur at n; omega
  obtain ⟨pkt,_,dims⟩ := shortBasicVisitRoom D q
  have space : q+64*2^r*(m+r+2)^2 ≤ w.hi := (shell_basic_space p B hp ad hj).trans fit.1
  have dim : m+2*r<w.hi := dims.trans_le space
  have after : q ≤ Mapped.preparedBase (Mapped.frame q m r) r := by
    have a := Mapped.basicRoom q m r (show 257<q by dsimp [q,askWork]; omega)
    have b : BasicPreparation.scratch q m r+2*(m*r) ≤ Mapped.frame q m r := a.basisEnd
    change q ≤ Mapped.frame q m r+2+3*r
    dsimp only [BasicPreparation.scratch] at b; omega
  have endAt : q+2*(m*r)<w.hi := lt_of_le_of_lt (Nat.add_le_add_right after _) (pkt.trans_le space)
  have cap : reserveWords m d (width B)+_+2 ≤ _ := fit.2
  have wd : width D+_+_+_+r+2 ≤ reserveWords m d (width B) := shell_basic_words B ad hj
  have words := C5.Widths.plane_of_width D (show width D≤(w.env 0).width by omega)
  intro u h
  have enter := ((known_append ..).mp h).1
  obtain ⟨x,k,st,_,_,post⟩ := stageIn w D fp cur src hf fresh buf (by omega) (by omega) (show q<w.hi from (Nat.le_add_right ..).trans_lt endAt) u enter
  obtain ⟨z,l,last,_⟩ := askHeadIn D w fp cur src hf fresh buf (by omega) (by omega) endAt words x post
  exact ⟨z,k+l,st.seq last⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
