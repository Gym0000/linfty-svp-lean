import LinftySVP.Layered.Impl.ReduceBasis.TopPublicSelect
import LinftySVP.Layered.Impl.ReduceBasis.TopDirect

/-! The small-suffix branch in the public window: the projected-basis copy,
the five frame reads, the raw register setup and the root reload are proved
here. The query wrapper itself remains a public rule. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26 Assembly
open SlideMemory (Slice Known Journal reg field scalar)

theorem reloadP (w : Window) (fp : ℕ) (hp : 257<fp) (fb : fp<w.hi) :
    PRule w rootAgain {3} [reg 1 257,reg 257 fp] [reg 3 fp] 1 := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
  obtain ⟨h1,h257⟩ := h
  refine ⟨evalBlock [.load 3 1] u,1,?_,le_rfl,?_,?_⟩
  · exact Steps.atom (.load 3 1) (by simp [Named.Op.lower]) (by
      simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h1,h257]
      window_close)
  · exact evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress])
  · simp [SlideMemory.known_cons,reg,SlideMemory.scalar_holds,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,h1,h257]

theorem directRegistersP (w : Window) (rp dst p m d : ℕ) (high : 256<w.hi) (hr : rp<w.hi) (hd : dst<w.hi)
    (hm : m<w.hi) (hdd : 2*d<w.hi) (top : p+2*m*d<w.hi) :
    PRule w (Layered.block directOps) (Finset.Ico 3 257)
      [reg 141 rp,reg 4 dst,reg 5 p,reg 6 m,reg 7 d] (oracleRegs rp dst p m d) 11 := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
  obtain ⟨h141,h4,h5,h6,h7⟩ := h
  have md2 : m*(d+d)<w.hi := by have : m*(d+d)=2*m*d := by ring
                                omega
  refine ⟨evalBlock directOps u,11,Steps.block _ ?_,le_rfl,?_,?_⟩
  · simp [safeBlock,safeOp,directOps,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,
      Finsupp.update_apply,h141,h4,h5,h6,h7]
    (repeat' apply And.intro) <;> first
      | omega
      | exact abBelow (by omega)
      | exact bitsBelow (by omega)
      | (rw [← Nat.cast_add]; exact bitsBelow (by omega))
      | (rw [← Nat.cast_mul]; exact bitsBelow (by omega))
      | (rw [← Nat.cast_mul,← Nat.cast_add]; exact bitsBelow (by omega))
      | (rw [← Nat.cast_add,← Nat.cast_mul]; exact bitsBelow md2)
  · exact evalBlock_frame (by simp [directOps,writesIn,Named.Op.lower,bank,Op.writeAddress])
  · simp [directOps,oracleRegs,SlideMemory.known_cons,reg,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,h141,h4,h5,h6,h7] <;> constructor <;> ring

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· top_load_reads); (· decide)))
theorem directSetupP (w : Window) (fp rp dst p m d : ℕ) (hf : 257<fp) (slots : fp+50<w.hi) (hr : rp<w.hi)
    (hd : dst<w.hi) (hp : p<w.hi) (hm : m<w.hi) (hdd : 2*d<w.hi) (top : p+2*m*d<w.hi) :
    PRule w querySetup (Finset.Ico 3 257) (queryFields fp rp dst p m d) (oracleRegs rp dst p m d)
      (3+(3+(3+(3+(3+(11+0)))))) := by
  apply beginP
  apply advanceP (loadP w fp queryRecord rp 141 hf (by simp [queryRecord]; omega) hr)
  · slide_read_sources
  · decide
  stp advanceP (loadP w fp coeff dst 4 hf (by simp [coeff]; omega) hd)
  stp advanceP (loadP w fp SlideCalls.cursor p 5 hf (by simp [SlideCalls.cursor]; omega) hp)
  stp advanceP (loadP w fp SlideCalls.rows m 6 hf (by simp [SlideCalls.rows]; omega) hm)
  stp advanceP (loadP w fp suffixRank d 7 hf (by simp [suffixRank]; omega) (by omega))
  apply advanceP (directRegistersP w rp dst p m d (by omega) hr hd hm hdd top)
  · top_load_reads
  · exact fun _ h => h
  exact finishP (by slide_read_sources)

def directAreaP (fp p m d : ℕ) (QA : Finset ℕ) :=
  Finset.Ico 3 257 ∪ {fp+48} ∪ Finset.Ico p (p+2*(m*d)) ∪ QA

macro "direct_bounds" : tactic => `(tactic|
  (simp only [directAreaP,SlideMemory.copyWrites,SlideMemory.fieldWrites,SlideDescriptors.bank,
    show ctl=256 from rfl,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,queryRecord,coeff,
    projection,suffixRank,SlideCalls.cursor,SlideCalls.rows] at * <;> omega))
macro "direct_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (SlideMemory.park_scalar ..).mpr; assumption)
    | (apply (SlideMemory.park_scalar ..).mpr; direct_bounds)
    | (apply SlideMemory.park_plane; intro _ _ _; direct_bounds)
    | (apply SlideMemory.parkCoeff; intro _ _ _; direct_bounds)))

set_option hygiene false in local macro "stp2 " t:term : tactic =>
  `(tactic| (apply $t; (· direct_reads); (· intro i h; direct_bounds)))
/-- `directFrame` in the public window, for an arbitrary query text that runs
there; the projected basis copy needs its words to fit the window. -/
theorem directP (w : Window) {m d} (B : Mat m d) (fp rp dst p src : ℕ) (q : Text) (QA : Finset ℕ) (qFee : ℕ)
    (hf : 257<fp) (room : SlideQuery.Room rp dst p d) (frameEnd : fp+96 ≤ p)
    (fromB : SlideMemory.Buffer fp p src (2*(m*d))) (top : p+2*(m*d)<w.hi) (hm : m<w.hi) (hdd : 2*d<w.hi)
    (q1 : 1∉QA) (q257 : 257∉QA)
    (query : PRule w q QA (oracleRegs rp dst p m d ++ [SlideMemory.basis p B])
      [SlideMemory.coeff dst (selectCoeff B).out] qFee)
    (wide : ∀ i, bits (SlideWire.word B i) ≤ (w.env 0).width) :
    PRule w (directQuery q) (directAreaP fp p m d QA) (directInputs B fp rp dst p src)
      [reg 3 fp,SlideMemory.coeff dst (selectCoeff B).out]
      (copyCost m d+((3+(3+(3+(3+(3+(11+0))))))+(qFee+(1+0)))) := by
  have sh := fromB.high; have se := fromB.ending; have sf := fromB.separated
  change src+2*(m*d) ≤ fp ∨ fp+96 ≤ src at sf
  have rpHigh := room.above; have rpEnd := room.desc; have dstEnd := room.output
  have nd : 2*m*d=2*(m*d) := by ring
  unfold copyCost
  apply beginP
  stp2 advanceP (copyPlaneP w B fp 0 18 19 11 src p hf sh (by omega) (by omega) (by decide) (by decide) (Or.inr se)
    (by omega) (by decide) (by decide) (by decide) (by decide) hm (by omega) (by omega) (by omega) (by omega)
    (by omega) wide)
  stp2 advanceListP (directSetupP w fp rp dst p m d hf (by omega) (by omega) (by omega) (by omega) hm hdd
    (by omega))
  apply advanceP query
  · direct_reads
  · exact Finset.subset_union_right
  stp2 advanceP (reloadP w fp hf (by omega))
  exact finishP (by direct_reads)

/-- The small branch of round j at the root layout reduces to the query text
running in the public window, plus the projected-basis word widths. -/
theorem smallBranch_of_query (w : Window) {n} (B : RationalBasis n) (j : Fin n) (c : ColumnLayout n (n-j.val))
    (q t : Text) (QA : Finset ℕ) (selTop qFee : ℕ) (small : n-j.val<64)
    (top : c.work+2*(n*(n-j.val))<w.hi) (nb : n<w.hi) (q1 : 1∉QA) (q257 : 257∉QA)
    (QAin : QA⊆selectArea c.fp c.work c.record c.coeff (n-j.val) selTop)
    (selHi : c.work+2*(n*(n-j.val)) ≤ selTop)
    (query : PRule w q QA (oracleRegs c.record c.coeff c.work n (n-j.val) ++
        [SlideMemory.basis c.work (C5.block B j.val (n-j.val))])
      [SlideMemory.coeff c.coeff (selectCoeff (C5.block B j.val (n-j.val))).out] qFee)
    (wide : ∀ i, bits (SlideWire.word (C5.block B j.val (n-j.val)) i) ≤ (w.env 0).width) :
    PRule w (if n-j.val<64 then directQuery q else shortCall t)
      (selectArea c.fp c.work c.record c.coeff (n-j.val) selTop)
      (selectInputs (C5.block B j.val (n-j.val)) c.fp c.work c.projection c.record c.coeff)
      [reg 3 c.fp,SlideMemory.coeff c.coeff (selectCoeff (C5.block B j.val (n-j.val))).out]
      (copyCost n (n-j.val)+((3+(3+(3+(3+(3+(11+0))))))+(qFee+(1+0)))) := by
  rw [if_pos small]
  have pHi := c.above; have pEnd := c.packetEnd; have fEnd := c.frameEnd
  have mEnd : c.projection+2*(n*(n-j.val)) ≤ c.record := c.projectEnd
  have rEnd := c.recordEnd; have zEnd : c.coeff+(n-j.val) ≤ c.embed := c.coeffEnd
  have eEnd := c.embedEnd; have cEnd := c.matrixEnd
  have room : SlideQuery.Room c.record c.coeff c.work (n-j.val) := ⟨by omega,rEnd,by omega⟩
  have projBuffer : SlideMemory.Buffer c.fp c.work c.projection (2*(n*(n-j.val))) :=
    ⟨⟨by omega,Or.inr fEnd⟩,by omega⟩
  apply (directP w (C5.block B j.val (n-j.val)) c.fp c.record c.coeff c.work c.projection q QA qFee (by omega) room
    (by omega) projBuffer top nb (by omega) q1 q257 query wide).weaken
  · intro u h
    apply SlideMemory.known_of_subset _ h
    intro x hx
    simp only [directInputs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [selectInputs,suffixRank,projection,queryRecord,coeff]
  · exact fun _ _ _ _ h => h
  · intro i hi
    simp only [directAreaP,Finset.mem_union] at hi
    rcases hi with ((h|h)|h)|h
    · simp only [selectArea,Finset.mem_union]; left; left; left; left; left; exact h
    · simp only [Finset.mem_singleton] at h; subst h
      simp [selectArea]
    · simp only [Finset.mem_Ico] at h
      simp only [selectArea,Finset.mem_union,Finset.mem_Ico]; right; omega
    · exact QAin h
  · exact le_rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
