import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitOpenV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunVolume
import LinftySVP.Layered.Impl.ReduceBasis.MVExactGluePlanes
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitChildrenV6

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory RegisterBounds
open ConditionBank (code)
open private volumeProof from LinftySVP.Layered.Impl.ReduceBasis.MVExactVolumeV4
open private volumeArrayRule from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunVolume

local macro "vol_bounds" : tactic => `(tactic|
  (simp only [volumeWrites,numericalBank,RegisterBounds.holes,Face.bankArea,Gram.owned,
    basicWrites,planeWrites,copySlotWrites,SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,
    Port.reg,show ctl=256 from rfl,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_Icc,Finset.mem_Ico] at * <;> omega))
local macro "vol_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; exact fun h => (Finset.mem_sdiff.mp h).2 (by decide))
    | (apply (park_scalar ..).mpr; vol_bounds)
    | (apply park_plane; intro i lo hi; vol_bounds)))

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· vol_reads); (· intro i h; vol_bounds)))
theorem shellVolumeIn {m d G} (w : Window) (B : Mat m d) (fp p bp k : ℕ) (hf : 257<fp)
    (fe : fp+96 ≤ p) (src : Buffer fp p bp (2*(m*d))) (ad : SlideOracleV2.Admissible B) (kd : k≤d)
    (lim : Gram.limit p m d<w.hi) (mh : m<w.hi) (dh : d<w.hi)
    (wd : Kern.Widths m G (w.env 0).width) (gw : Kern.GramWidth B G)
    (vw : 2*SlideVolume.volumeWidth B+1≤(w.env 0).width) (ro : SlideHistory.rounds B k<w.hi)
    (wide : ∀ i, bits (SlideWire.word B i) ≤ (w.env 0).width) :
    let bits := (prefixVolume (denominator B) B (d-k)).num.natAbs.size
    Top.PRule w (code (SlideMatrices.volume 0 55 20 5 69 71)) (volumeWrites fp p m d)
      [reg 14 fp,field fp 0 m,field fp 55 d,field fp 20 bp,field fp 5 k,field fp 11 p,SlideMemory.basis bp B]
      [field fp 69 (SlideHistory.rounds B k),field fp 71 bits] (SlideGram.frameSteps B k) := by
  intro bits
  have be := src.ending
  have bf : bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp := src.separated
  obtain ⟨ns,nt⟩ := SlideGram.extent p m d
  have raw := volumeProof.sharpen (SlideGram.volumePaid B p k (by omega) ad) (fun _ h =>
    matrix_holds (by omega) ((scalar_holds ..).mp h.1) ((scalar_holds ..).mp h.2.1) ((scalar_holds ..).mp h.2.2.1))
  obtain ⟨_,go⟩ := volumeArrayRule w B p k (by omega) kd ad lim.le wd gw vw
  have kernel := Kern2.paidP raw (w := w) (fun u h => by
    obtain ⟨v,k,st,_⟩ := go u h
    exact ⟨v,k,st⟩)
  have ready : bits+1 < w.hi := ro
  change Top.PRule w (seqs [code (SlideMatrices.copyMat 0 55 20 11),code (SlideWorkspace.basic 0 55 11),
    readParent 5 230,SlideVolume.arrayCode,writeParent 69 190,writeParent 71 206]) _ _ _ _
  apply Top.beginP
  adv₂ (gluePlane w B fp 0 55 20 11 bp p hf (src.high) (by omega) (by omega) (by decide) (by decide)
    (Or.inr be) (by omega) (by decide) (by decide) (by decide) (by decide) mh dh (by omega) (by omega) wide)
  adv₂ (glueBasic w fp 0 55 11 m d p hf (by omega) (by decide) (by decide) (by decide) mh dh (by omega))
  adv₂ (read_parent_in w fp 5 k 230 hf (by omega) (Top.bitsBelow (by omega)))
  adv₂ kernel
  adv₂ (write_parent_in w fp 69 (bits+1) 190 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  adv₂ (write_parent_in w fp 71 bits 206 (by decide) hf (by omega) (Top.bitsBelow (by omega)))
  exact Top.finishP (by vol_reads)

local macro "layout_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp <;> omega))
local macro "layout_sub" : tactic => `(tactic|
  (intro i h; simp [layoutWrites] at h ⊢; omega))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· unfold layoutArgs; layout_reads); (· layout_sub)))
set_option hygiene false in
local macro "layout_arith " mul:term "," dst:term "," a:term "," b:term "," x:term "," y:term : tactic =>
  `(tactic| adv (glueFieldArithmetic w $mul fp $dst $a $b $x $y hf (by omega) (by omega)
    (by omega) (by omega) (by omega) (by simp only [Bool.false_eq_true,↓reduceIte]; omega)))
/-- The canonical header arithmetic is evaluated at the exact child base and under its final scratch pointer. -/
theorem shellLayoutIn {m d} (w : Window) (D : Mat m d) (fp cur : ℕ) (hf : 257<fp) (fresh : fp+96≤cur)
    (mh : m<w.hi) (dh : d<w.hi) (top : SlidePort.scratchBase (cur+7) (Mapped.shortArgs D) .shortVia < w.hi) :
    Top.PRule w (code (seqs layoutParts)) (layoutWrites fp) (layoutArgs fp cur m d (SlideHistory.rounds D (half d)))
      (childLayoutFields D fp (cur+7)) 157 := by
  let R := SlideHistory.rounds D (half d)
  let count := R*3+1
  let f := cur+7
  let b := f+96
  let u := b+2*(m*d)
  let z := u+2*(d*d)
  let out := z+d
  let dir := out+2*(d*d)
  let data := dir+5*count
  obtain ⟨ds,dt,wk⟩ := child_layout_tail D f
  have stop : data+count*(2*(m*d)+d)<w.hi := wk ▸ top
  have eqs : f=cur+7 ∧ b=f+96 ∧ u=b+2*(m*d) ∧ z=u+2*(d*d) ∧ out=z+d ∧
      dir=out+2*(d*d) ∧ data=dir+5*count ∧ count=R*3+1 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨f₀,b₀,u₀,z₀,o₀,d₀,a₀,c₀⟩ := eqs
  change Top.PRule w (seqs (layoutParts.map code)) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 10+(8+(8+(8+(11+(10+(11+(10+(10+(10+(10+(10+(11+(10+(10+(10+(0))))))))))))))))) ?_ (by decide)
  layout_arith true, 68, 69, 72, R, 3
  adv (visitOffsetIn w fp 68 68 (R*3) 1 hf (by omega) (by omega) (by omega))
  adv (visitOffsetIn w fp 60 11 cur 7 hf (by omega) (by omega) (by omega))
  adv (visitOffsetIn w fp 61 60 f 96 hf (by omega) (by omega) (by omega))
  adv (glueTwo w fp 71 0 55 m d hf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  layout_arith false, 62, 61, 71, b, (2*(m*d))
  adv (glueTwo w fp 70 55 55 d d hf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  layout_arith false, 63, 62, 70, u, (2*(d*d))
  layout_arith false, 64, 63, 55, z, d
  layout_arith false, 65, 64, 70, out, (2*(d*d))
  layout_arith true, 71, 74, 68, 5, count
  layout_arith false, 66, 65, 71, dir, (5*count)
  adv (glueTwo w fp 71 0 55 m d hf (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  layout_arith false, 71, 71, 55, (2*(m*d)), d
  layout_arith true, 71, 68, 71, count, (2*(m*d)+d)
  layout_arith false, 67, 66, 71, data, (count*(2*(m*d)+d))
  apply Top.finishP
  change Journal.Reads _ (childLayoutFields D fp f)
  simp only [childLayoutFields,wk,dt,ds,SlidePort.basisBase,SlidePort.changeBase,SlidePort.coeffBase,
    SlidePort.outputBase,SlideCalls.frameWords]
  layout_reads

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
