import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitOpenV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitProjectKernelsV7
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitStateV6
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitRoomV7

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open FasterSVP.GDD26 (FullColRank intMatrixRat)

section
set_option maxHeartbeats 1000000
local macro "allocation_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (park_scalar ..).mpr <;> simp <;> omega))
local macro "allocation_sub" : tactic => `(tactic|
  (intro i h; simp [matrixHeaderWrites] at h ⊢; omega))
set_option hygiene false in local macro "gm " s:term:max r1:term:max r2:term:max m1:term:max d1:term:max p1:term:max : tactic =>
  `(tactic| (apply Top.advanceP (glueMatrix w parent $s $r1 $r2 $m1 $d1 $p1 hp (by decide) (by decide) (by decide) (by decide)
    slots (by decide) (by decide) (by decide) (by omega) (by omega) (by dsimp [a,iterationPlanes]; omega)); (· allocation_reads); (· allocation_sub)))

theorem visitMatrixHeadersIn (w : Window) (parent cur m d r : ℕ) (hp : 257<parent)
    (slots : parent+96≤w.hi) (mh : m<w.hi) (dh : d<w.hi) (rh : r<w.hi)
    (endAt : (iterationPlanes cur m d r).stop<w.hi) :
    Top.PRule w (code (seqs iterationMatrices)) (matrixHeaderWrites parent)
      [reg 14 parent,field parent 0 m,field parent 1 d,field parent 55 r,field parent 11 (cur+3)]
      (matrixAddresses parent (iterationPlanes cur m d r)) 243 := by
  let a := iterationPlanes cur m d r
  change Top.PRule w (seqs (iterationMatrices.map code)) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 27+(27+(27+(27+(27+(27+(27+(27+(27+(0)))))))))) ?_ (by decide)
  dsimp only [iterationPlanes] at endAt
  gm 18 0 1 m d a.basis
  gm 19 0 55 m r a.projected
  gm 20 0 55 m r a.dual
  gm 22 55 55 r r a.install
  gm 23 55 55 r r a.returned
  gm 24 0 55 m r a.lifted
  gm 25 55 55 r r a.reduced
  gm 26 55 55 r r a.combined
  gm 27 1 1 d d a.embedded
  exact Top.finishP (by unfold matrixAddresses; allocation_reads)

theorem visitBeforeProjectIn (w : Window) {m d W} (B : Mat m d) (U : Change d) (p parent cur r first last : ℕ)
    (hp : 257 < p) (endB : p+2*(m*d)=parent) (newNode : parent+96+2*(d*d) ≤ cur)
    (prior : last=0 ∨ parent+96 ≤ last ∧ last+3 ≤ cur) (apartChange : last=0 ∨ parent+96+2*(d*d) ≤ last)
    (mh : m<w.hi) (dh : d<w.hi) (rh : r<w.hi) (pos : 0<d)
    (lim : LLL.limit (iterationPlanes cur m d r).stop m d<w.hi)
    (wi : ∀ i j, Rational.Width (B i j) W) (wu : ∀ i j, Rational.Width (U i j : ℚ) W)
    (dot : 1+d*(2*W+1) ≤ (w.env 0).width) (wa : ∀ i j, Rational.Width (applyChange B U i j) (w.env 0).width) :
    let a := iterationPlanes cur m d r
    Top.PRule w (code (seqs beforeProjectParts)) (beforeProjectWrites parent cur last m d r)
      (beforeProjectArgs B U p parent cur r first last)
      ((matrixAddresses parent a)++[SlideMemory.basis a.basis (C5.applyChange B U),field parent 59 cur,
        field parent 57 cur,field cur 0 0]++linkedFields parent first last cur)
      (41+(243+(applyFee m d (width B+width (intMatrixRat U))+0))) := by
  intro a
  have beginAt : a.basis=cur+3 := rfl
  have writeEnd : a.basis+2*(m*d)=a.projected := rfl
  have endArena : a.projected ≤ a.stop := by dsimp [a,iterationPlanes]; omega
  let l : MatrixRoom m d := {
    fp := parent, b := p, u := parent+96, out := a.basis, p := a.stop, high := (by omega),
    frameEnd := by change parent+96 ≤ a.stop; omega,
    basisFrame := ⟨hp,Or.inl endB.le⟩,changeFrame := ⟨by omega,Or.inr le_rfl⟩,
    outFrame := ⟨by omega,Or.inr (by change parent+96 ≤ a.basis; omega)⟩,
    basisEnd := by omega,changeEnd := by omega,outEnd := by omega }
  have room := numericalRoom a.stop m d
  have lastStop : a.stop < w.hi := by change LLL.limit a.stop m d<w.hi at lim; omega
  have run := glueApply w l 1 2 10 18 B U (Or.inl (by decide)) (by decide) (by decide) (by decide)
    mh dh pos lim wi wu dot wa
  change Top.PRule w _ (numericalBank ∪ {parent+42,parent+43,parent+48} ∪ Finset.Ico a.stop (LLL.limit a.stop m d) ∪
    Finset.Ico a.basis (a.basis+2*(m*d))) [reg 14 parent,field parent 0 m,field parent 1 d,field parent 2 p,
    field parent 10 (parent+96),field parent 18 a.basis,field parent 11 a.stop,SlideMemory.basis p B,SlideMemory.change (parent+96) U]
    [SlideMemory.basis a.basis (C5.applyChange B U)] _ at run
  rw [writeEnd] at run
  let ms := iterationMatrices.map code
  have mat := visitMatrixHeadersIn w parent cur m d r (by omega) (by omega) mh dh rh lastStop
  change Top.PRule w (seqs ms) _ _ _ _ at mat
  change Top.PRule w (.seq (code ConditionProgram.openChunk) (SlideLink.before ms (seqs [code (SlideMatrices.applyChange 0 1 2 10 18)]))) _ _ _ _
  apply Top.beginP
  apply Top.advanceP (visitOpenIn w parent first last cur (by omega) (by omega) (by omega) (prior.imp_right fun h => ⟨h.1,by omega⟩))
  · unfold beforeProjectArgs; slide_read_sources
  · intro i h
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
  apply Top.advanceListP mat
  · unfold beforeProjectArgs; slide_read_sources
    all_goals apply (park_scalar ..).mpr <;> by_cases e : last=0 <;> simp [openWrites,linkWrites,e,show ctl=256 from rfl] <;> omega
  · intro i h
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h))))
  apply Top.advanceP run
  · unfold beforeProjectArgs matrixAddresses; slide_read_sources
    all_goals first
      | (apply (park_scalar ..).mpr; by_cases e : last=0 <;> simp [matrixHeaderWrites,openWrites,linkWrites,e,show ctl=256 from rfl] <;> omega)
      | (apply park_plane; intro i lo hi; by_cases e : last=0 <;> simp [matrixHeaderWrites,openWrites,linkWrites,e,show ctl=256 from rfl] <;> omega)
  · intro i h
    change i∈(_ ∪ _ ∪ numericalBank ∪ _ ∪ _ ∪ _)
    simp only [Finset.mem_union] at h ⊢
    tauto
  apply Top.finishP
  by_cases empty : last=0
  all_goals simp only [matrixAddresses,linkedFields,empty,if_true,if_false,List.cons_append,List.nil_append]
  all_goals slide_read_sources
  all_goals apply (park_scalar ..).mpr <;>
    simp [matrixHeaderWrites,numericalBank,RegisterBounds.holes,Face.bankArea] <;> omega
end

local macro "project_keep" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) only [beforeProjectWrites,projectWrites,numericalBank,RegisterBounds.holes,
    Face.bankArea,matrixHeaderWrites,openWrites,linkWrites,show ctl=256 from rfl,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,Finset.mem_sdiff,Finset.mem_Ico,Nat.add_zero,ite_true,ite_false]
   all_goals (try split) <;> simp (config := {failIfUnchanged := false}) only [Finset.mem_singleton,Finset.mem_insert]
   all_goals simp (config := {failIfUnchanged := false}) <;> omega))
local macro "project_read" : tactic => `(tactic|
  (slide_read_sources
   all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro i lo hi)
   all_goals project_keep))

theorem visitProjectionRule (w : Window) {m d W G V} (B : Mat m d) (U : Change d) (p fp cur r first last : ℕ)
    (hp : 257<p) (origin : p+2*(m*d)=fp) (newNode : fp+96+2*(d*d) ≤ cur)
    (prior : last=0 ∨ fp+96+2*(d*d) ≤ last ∧ last+3 ≤ cur) (unit : IsUnit U.det)
    (ad : SlideOracleV2.Admissible B) (inside : r≤d)
    (mh : m<w.hi) (dh : d<w.hi) (twice : 2*r≤w.hi)
    (appTop : LLL.limit (iterationPlanes cur m d r).stop m d<w.hi)
    (blockTop : SlideBlock.limit (iterationPlanes cur m d r).stop m d r<w.hi)
    (dualTop : LLL.limit (iterationPlanes cur m d r).stop m r<w.hi)
    (wi : ∀ i j, Rational.Width (B i j) W) (wu : ∀ i j, Rational.Width (U i j : ℚ) W)
    (dot : 1+d*(2*W+1)≤(w.env 0).width)
    (wa : ∀ i j, Rational.Width (applyChange B U i j) (w.env 0).width)
    (wd : Kern.Widths m G (w.env 0).width) (gram : Kern.GramWidth (applyChange B U) G)
    (dual : KernDual.DualWidths (C5.block (applyChange B U) 0 r) V (w.env 0).width) :
    let C := applyChange B U
    let P := C5.block C 0 r
    Top.PRule w (code (seqs projectionParts)) (projectionChanges fp cur last m d r)
      (beforeProjectArgs B U p fp cur r first last) (projectionData B U fp cur r first last)
      ((41+(243+(applyFee m d (width B+width (intMatrixRat U))+0)))+
        (SlideShort.blockFee C r+(reverseFee P+0))) := by
  intro C P
  let a := iterationPlanes cur m d r
  have f0 : a.basis=cur+3 := rfl
  have f1 : a.basis+2*(m*d)=a.projected := rfl
  have f2 : a.projected+2*(m*r)=a.dual := rfl
  have f3 : a.dual+2*(m*r) ≤ a.stop := by dsimp [a,iterationPlanes]; omega
  have makeBuffer (x n : ℕ) (lo : fp+96 ≤ x) (up : x+n ≤ a.stop) : Buffer fp a.stop x n :=
    ⟨⟨by omega,Or.inr lo⟩,up⟩
  have rankC : FullColRank C := FasterSVP.GDD26.fullColRank_mul_intMatrix B ad.independent U unit
  have early := visitBeforeProjectIn w B U p fp cur r first last hp origin newNode
    (prior.imp_right (fun h => ⟨by omega,h.2⟩)) (prior.imp_right And.left) mh dh (by omega) ad.positive appTop wi wu dot wa
  change Top.PRule w (seqs (beforeProjectParts.map code)) _ _ (matrixAddresses fp a++[SlideMemory.basis a.basis C,
    field fp 59 cur,field fp 57 cur,field cur 0 0]++linkedFields fp first last cur) _ at early
  have b := visitBlockIn w C fp a.stop a.basis a.projected r (by omega) (by omega)
    (makeBuffer _ _ (by omega) (by omega)) (makeBuffer _ _ (by omega) (by omega)) rankC mh dh (by omega) blockTop twice wd gram
  have rev := visitReverseIn w P fp a.stop a.projected a.dual (by omega) (by omega)
    (makeBuffer _ _ (by omega) (by omega)) (makeBuffer _ _ (by omega) f3) (C5.block_rank C rankC 0 r (by omega)) mh (by omega) dualTop dual
  change Top.PRule w (SlideLink.before (beforeProjectParts.map code) (seqs [code (SlideMatrices.blockMatrix 0 1 18 40 55 19),
    code (SlideMatrices.dual true 0 55 19 20)])) _ _ _ _
  dsimp only [a] at *
  apply Top.beginP
  apply Top.advanceListP early
  · exact fun _ h => h
  · exact Finset.subset_union_left.trans Finset.subset_union_left
  apply Top.advanceP b
  · unfold beforeProjectArgs matrixAddresses
    by_cases e : last=0
    all_goals simp only [linkedFields,e,ite_true,ite_false,List.cons_append,List.nil_append]
    all_goals project_read
  · exact Finset.subset_union_right.trans Finset.subset_union_left
  apply Top.advanceP rev
  · unfold beforeProjectArgs matrixAddresses
    by_cases e : last=0
    all_goals simp only [linkedFields,e,ite_true,ite_false,List.cons_append,List.nil_append]
    all_goals project_read
  · exact Finset.subset_union_right
  apply Top.finishP
  dsimp only [projectionData]
  by_cases e : last=0
  all_goals simp only [matrixAddresses,linkedFields,e,ite_true,ite_false,List.cons_append,List.nil_append]
  all_goals project_read

/-- The physical projection prefix runs in every window fitting the original reservation. -/
theorem visitProjection {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    ExecutesIn w (code (seqs projectionParts)) (iterationInput p B d j) := by
  let fp := p+2*m*d
  let l := visitLayouts B fp j
  let U := (conditionPrefix B j).out
  let C := applyChange B U
  let r := d-j
  let P := C5.block C 0 r
  let W := width B+width (intMatrixRat U)
  let G := ShortPage.gramData C
  have rankC : FullColRank C := FasterSVP.GDD26.fullColRank_mul_intMatrix B ad.independent U (prefix_unit B j)
  have origin : p+2*(m*d)=fp := by dsimp only [fp]; ring
  have cur := (visitLayouts_ok B fp j hj.le).cursor
  change fp+96+2*(d*d)≤l.cursor at cur
  have top : reserveTop p B ≤ w.hi := fit.1
  obtain ⟨_,start,ce,dm⟩ := visit_frame_room p B hp ad hj
  change l.cursor+3 ≤ visitWork p B j at start
  have bound : m ≤ m*d := Nat.le_mul_of_pos_right m ad.positive
  have sq := Nat.le_mul_self d
  have rd : r≤d := Nat.sub_le ..
  have rr := visitKernelRoom p B hp ad hj (Or.inl rfl) (Nat.le_add_right m d)
    (Nat.le_add_left d m) (rd.trans (Nat.le_add_left d m))
  have dr := visitKernelRoom p B hp ad hj (Or.inl rfl) (Nat.le_add_right m d)
    (rd.trans (Nat.le_add_left d m)) (Nat.zero_le _)
  have prior := visit_prior p B hj
  change ClosedChunk.newest l.chunks=0 ∨ fp+96+2*(d*d)≤ClosedChunk.newest l.chunks ∧
    ClosedChunk.newest l.chunks+3≤l.cursor at prior
  have baseOne : 1≤width B := by unfold C5.width; omega
  have word := visitWordRoom ad hj fit (Nat.le_add_left d m) (show 1≤W by dsimp only [W]; omega) (by (dsimp only [W,U,visitOperandBits]; omega))
  have ceWide := visitWordRoom ad hj fit (Nat.zero_le _) (show 1≤width C by unfold C5.width; omega) (by (dsimp only [C,U,visitOperandBits]; omega))
  have gram := visitWordRoom ad hj fit (Nat.le_add_right m d)
    (show 1≤G by dsimp only [G,ShortPage.gramData]; omega) (by (dsimp only [G,C,U,visitOperandBits]; omega))
  have dual := Kern4.dualWidths₂ P (C5.block_rank C rankC 0 r (by dsimp only [r]; omega)) (visitPassRoom (j := j) ad fit)
  have run := visitProjectionRule w B U p fp l.cursor r (firstNode (ClosedChunk.order l.chunks))
    (ClosedChunk.newest l.chunks) hp origin cur prior (prefix_unit B j) ad rd (by omega) (by omega)
    (by omega) (rr.1.trans_le top) (rr.2.1.trans_le top) (dr.1.trans_le top)
    (C5.Widths.entry_of_width B (show width B≤W from Nat.le_add_right ..))
    (C5.Widths.entry_of_width (intMatrixRat U) (show width (intMatrixRat U)≤W from Nat.le_add_left ..))
    word.dot (C5.Widths.entry_of_width C ceWide.le) gram (ShortPage.gram_operands C rankC) dual
  intro u input
  obtain ⟨v,k,steps,_,_,_⟩ := run u (visitProjectionEntry input)
  exact ⟨v,k,steps⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
