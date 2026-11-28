import LinftySVP.Layered.Impl.ReduceBasis.TopRemaining

/-! The C5 row's parts: provider placements, fixed-code frames, install and widths.

The proofs of `SmallQueries` and `LargeSelects` combine provider placements with
the following caller frames:
- d<64: `SlideTopV2.DirectPlacements s` (rb) runs the provider in the public
  window (`direct_in_window`); `QueryWrapper` is the fixed copy/charge/record
  wrapper after any borrowed return there;
- d≥64: `SlideTopV2.ShortPlacements s` runs the canonical short child in the
  window (`short_in_window`); `ShortFrame` is the fixed `shortCall` frame
  around any child text that does so.
`InstallRules` is defined in `TopRemaining`. The projected block word bound used
here is `BlockWords`. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26 Assembly
open SlideMemory (Slice Known Journal reg field scalar change)
open ArrayAudit (facts)

/-! ### d<64: provider placement and the fixed query wrapper -/

/-- The cells written by the query wrapper after the provider returns. -/
def wrapperCells (rp dst d : ℕ) : Finset ℕ :=
  SlideQuery.bankCells ∪ words dst d ∪ SlideQuery.chargeCells ∪ SlideQuery.recordCells rp

/-- **(a, fixed code)** The query wrapper of `SlideQueryV2.code` (answer copy,
the two width meters and the five-word record) in the public window at the
root layout, from any borrowed answer of the exact provider, given that the
projected block's words fit the window (read by the width meter). Its fee is
`SlideQuery.overhead`, as in `SlideQueryV2.paid`. -/
def QueryWrapper : Prop :=
  ∀ (a : Input) (w : Window) (A : RationalBasis a.n), ReachableRequest a A → sized w a 2 (wordsB A) →
    ∀ j : Fin a.n, a.n-j.val<64 → (∀ i, bits (SlideWire.word (roundBlock A j) i) ≤ (w.env 0).width) → ∀ src : ℕ,
      src=0 ∨ (workBase (frameBase w a.n) a.n+2*a.n*(a.n-j.val) ≤ src ∧ src+(a.n-j.val) ≤ w.hi) →
      PFrag w (.seq SlideQuery.copyCode (.seq SlideQuery.chargeCode SlideQuery.recordCode))
        (wrapperCells (recordBase (frameBase w a.n) a.n) (coeffBase (frameBase w a.n) a.n) (a.n-j.val))
        (SlideQuery.Borrowed (roundBlock A j) (exactMV (roundBlock A j)).out (recordBase (frameBase w a.n) a.n)
          (coeffBase (frameBase w a.n) a.n) (workBase (frameBase w a.n) a.n) src
          (exactMV (roundBlock A j)).work (exactMV (roundBlock A j)).peak)
        (Known [SlideMemory.coeff (coeffBase (frameBase w a.n) a.n) (exactMV (roundBlock A j)).out])
        (SlideQuery.overhead (roundBlock A j) (exactMV (roundBlock A j)).out)

/-- The projected blocks' words fit the public window. -/
def BlockWords : Prop :=
  ∀ (a : Input) (w : Window) (A : RationalBasis a.n), ReachableRequest a A → sized w a 2 (wordsB A) →
    ∀ j : Fin a.n, ∀ i, bits (SlideWire.word (roundBlock A j) i) ≤ (w.env 0).width

theorem smallQueries_of_parts (s : SlideOracleV2.Interface (@exactMV)) (place : SlideTopV2.DirectPlacements s)
    (wrap : QueryWrapper) (blockWords : BlockWords) : SmallQueries s := by
  intro a w A reach sz j small
  have wide := blockWords a w A reach sz j
  have hi := w.above
  have jn := j.isLt
  have e1 := packetEnd w a.n
  have e2 := rootWords (frameBase w a.n) a.n
  have hp : 257<workBase (frameBase w a.n) a.n := by omega
  obtain ⟨areaHi,rel⟩ := place a A reach j small _ hp
  have fit := childFits sz rel
  clear rel
  have e4 := (rootRoom sz).2.2.2
  have pageRoom := childRoom sz
  generalize page a.n a.S = P at e4 pageRoom areaHi
  have ad : SlideOracleV2.Admissible (roundBlock A j) := SlideOracleV2.round_suffix A reach.1.1 j
  have heap := s.heap (roundBlock A j) hp
  have rb : recordBase (frameBase w a.n) a.n=frameBase w a.n+96+2*(a.n*a.n) := rfl
  have cb : coeffBase (frameBase w a.n) a.n=recordBase (frameBase w a.n) a.n+5 := rfl
  have sel : (selectCoeff (roundBlock A j)).work=(query (@exactMV) (roundBlock A j)).work ∧
      (selectCoeff (roundBlock A j)).out=(exactMV (roundBlock A j)).out := by
    rw [show selectCoeff (roundBlock A j)=query (@exactMV) (roundBlock A j) from ite_eq_left small]
    exact ⟨rfl,rfl⟩
  have lo1 : workBase (frameBase w a.n) a.n ≤ (s.area (workBase (frameBase w a.n) a.n) (roundBlock A j)).lo := by
    omega
  have hi1 : (s.area (workBase (frameBase w a.n) a.n) (roundBlock A j)).hi ≤ w.hi := by
    simp only [roundBlock] at *; omega
  refine ⟨SlideQueryV2.area s (recordBase (frameBase w a.n) a.n) (coeffBase (frameBase w a.n) a.n)
      (workBase (frameBase w a.n) a.n) (roundBlock A j),
    (query (@exactMV) (roundBlock A j)).work+SlideOracleV2.extra (roundBlock A j)+
      SlideQuery.overhead (roundBlock A j) (exactMV (roundBlock A j)).out,?_,?_,?_,?_,?_⟩
  · intro i hm
    simp only [SlideQueryV2.area,MVTrace.Area.cells,SlideQuery.bankCells,words,SlideQuery.chargeCells,widthWrites,
      billWrites,locals,SlideQuery.recordCells,selectArea,show ctl=256 from rfl,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,Finset.mem_Ico,Finset.mem_sdiff,Finset.mem_Icc] at hm ⊢
    omega
  · simp only [SlideQueryV2.area,MVTrace.Area.cells,SlideQuery.bankCells,words,SlideQuery.chargeCells,widthWrites,
      billWrites,locals,SlideQuery.recordCells,show ctl=256 from rfl,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,Finset.mem_Ico,Finset.mem_sdiff,Finset.mem_Icc]
    omega
  · simp only [SlideQueryV2.area,MVTrace.Area.cells,SlideQuery.bankCells,words,SlideQuery.chargeCells,widthWrites,
      billWrites,locals,SlideQuery.recordCells,show ctl=256 from rfl,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,Finset.mem_Ico,Finset.mem_sdiff,Finset.mem_Icc]
    omega
  · rw [sel.2]
    intro u hu
    obtain ⟨par,seed⟩ := readyQuery (roundBlock A j) _ _ _ u hu
    obtain ⟨v,k,path,_,paid,frame,borrow,decoded,work,peak⟩ :=
      s.returns (workBase (frameBase w a.n) a.n) (roundBlock A j) ad hp w fit u seed
    have keep (i : ℕ) (lt : i<10) : v i=u i := frame _ (by simp [MVTrace.Area.cells]; omega)
    have params : SlideQuery.Params v (recordBase (frameBase w a.n) a.n) (coeffBase (frameBase w a.n) a.n)
        (workBase (frameBase w a.n) a.n) a.n (a.n-j.val) :=
      ⟨(keep 3 (by decide)).trans par.desc,(keep 4 (by decide)).trans par.answer,(keep 5 (by decide)).trans par.src,
       (keep 6 (by decide)).trans par.rows,(keep 7 (by decide)).trans par.rank⟩
    have lo2 : workBase (frameBase w a.n) a.n+2*(a.n*(a.n-j.val)) ≤
        (s.area (workBase (frameBase w a.n) a.n) (roundBlock A j)).lo := by
      simpa only [Nat.mul_assoc] using heap
    have input : SlideArray.Basis v (workBase (frameBase w a.n) a.n) (roundBlock A j) := by
      intro i k
      have ix : i.val*(a.n-j.val)+k.val<a.n*(a.n-j.val) := by
        have := i.isLt; have := k.isLt; nlinarith
      have cell := SlideQuery.seedBasis _ (roundBlock A j) u seed i k
      exact ⟨(frame _ (by simp [MVTrace.Area.cells]; omega)).trans cell.num,
        (frame _ (by simp [MVTrace.Area.cells]; omega)).trans cell.den⟩
    have ans : SlideOracle.answer v (a.n-j.val)=(exactMV (roundBlock A j)).out := congrArg Run.out decoded
    have wrapped : ∃ src : ℕ, (src=0 ∨ (workBase (frameBase w a.n) a.n+2*a.n*(a.n-j.val) ≤ src ∧
        src+(a.n-j.val) ≤ w.hi)) ∧
        SlideQuery.Borrowed (roundBlock A j) (exactMV (roundBlock A j)).out (recordBase (frameBase w a.n) a.n)
          (coeffBase (frameBase w a.n) a.n) (workBase (frameBase w a.n) a.n) src
          (exactMV (roundBlock A j)).work (exactMV (roundBlock A j)).peak v := by
      rcases borrow with null|⟨n,ptr,pos,start,stop⟩
      · refine ⟨0,Or.inl rfl,params,input,null,Or.inl ⟨rfl,?_⟩,work,peak⟩
        rw [← ans]; funext i; simp [SlideOracle.answer,null]
      · refine ⟨n,Or.inr ⟨heap.trans start,by omega⟩,params,input,ptr,Or.inr ⟨by omega,?_⟩,work,peak⟩
        intro i
        simpa [SlideOracle.answer,ptr,show n ≠ 0 by omega] using congrFun ans i
    obtain ⟨src,where_,borrowed⟩ := wrapped
    obtain ⟨z,k2,path2,fee2,frame2,post⟩ := wrap a w A reach sz j small wide src where_ v borrowed
    have paid' : k ≤ (query (@exactMV) (roundBlock A j)).work+SlideOracleV2.extra (roundBlock A j) := paid
    refine ⟨z,k+k2,path.seq path2,by omega,?_,post⟩
    have sub1 : (s.area (workBase (frameBase w a.n) a.n) (roundBlock A j)).cells ⊆
        SlideQueryV2.area s (recordBase (frameBase w a.n) a.n) (coeffBase (frameBase w a.n) a.n)
          (workBase (frameBase w a.n) a.n) (roundBlock A j) := by
      exact (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
    have sub2 : wrapperCells (recordBase (frameBase w a.n) a.n) (coeffBase (frameBase w a.n) a.n) (a.n-j.val) ⊆
        SlideQueryV2.area s (recordBase (frameBase w a.n) a.n) (coeffBase (frameBase w a.n) a.n)
          (workBase (frameBase w a.n) a.n) (roundBlock A j) := by
      exact Finset.union_subset_union (Finset.union_subset_union Finset.subset_union_right (Finset.Subset.refl _))
        (Finset.Subset.refl _)
    exact (frame.mono sub1).trans (frame2.mono sub2)
  · rw [sel.1,sel.2]

/-! ### d≥64: provider placement and the fixed shortCall frame -/

/-- **(a, fixed frame)** The `shortCall` frame (history measure with
`volume`, child layout, child call, readback) in the public window at the
root layout, around any child text whose canonical frame at the cursor runs
there within the selected model work (the conclusion of
`SlideTopV2.short_in_window`). The frame may use one `extra M`. -/
def ShortFrame : Prop :=
  ∀ (code : Text) (a : Input) (w : Window) (A : RationalBasis a.n), ReachableRequest a A →
    sized w a 2 (wordsB A) → ∀ j : Fin a.n, 64 ≤ a.n-j.val →
      (∃ top b, top ≤ w.hi ∧ b.fits w ∧
        SlideOracleV2.ShortPath code (workBase (frameBase w a.n) a.n) (shortArgs (roundBlock A j))
          (selectCoeff (roundBlock A j)) top b) →
      ∃ sFee, PRule w (shortCall (MV.ChildText.short code))
          (selectArea (frameBase w a.n) (workBase (frameBase w a.n) a.n) (recordBase (frameBase w a.n) a.n)
            (coeffBase (frameBase w a.n) a.n) (a.n-j.val) w.hi)
          (selectInputs (roundBlock A j) (frameBase w a.n) (workBase (frameBase w a.n) a.n)
            (projectBase (frameBase w a.n)) (recordBase (frameBase w a.n) a.n) (coeffBase (frameBase w a.n) a.n))
          [reg 3 (frameBase w a.n),
            SlideMemory.coeff (coeffBase (frameBase w a.n) a.n) (selectCoeff (roundBlock A j)).out] sFee ∧
        sFee ≤ (selectCoeff (roundBlock A j)).work+SlideOracleV2.extra (roundBlock A j)

theorem largeSelects_of_parts (s : SlideOracleV2.Interface (@exactMV)) (place : SlideTopV2.ShortPlacements s)
    (frame : ShortFrame) : LargeSelects s := by
  intro a w A reach sz j large
  have hi := w.above
  have e1 := packetEnd w a.n
  have e2 := rootWords (frameBase w a.n) a.n
  exact frame s.code a w A reach sz j large
    (SlideTopV2.short_in_window s sz j large (place a A reach j large _ (by omega)))

/-! ### The structure -/

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
