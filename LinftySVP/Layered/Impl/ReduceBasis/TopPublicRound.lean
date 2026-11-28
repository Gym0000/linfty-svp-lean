import LinftySVP.Layered.Impl.ReduceBasis.TopPublicRows
import LinftySVP.Layered.Impl.ReduceBasis.TopUniformRow

/-! One column round in the public window. The loop guards, cursors and
the two natural-number differences are checked here; the six numerical and
child transactions are the explicit public pieces of the round. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (Slice Known Journal reg field scalar change)
open private columnReady columnPost from LinftySVP.Layered.Impl.ReduceBasis.TopUniformRow
open private finalFrame from LinftySVP.Layered.Impl.ReduceBasis.TopFinish

theorem bitsDiff {w : Window} {x y : ℕ} (hx : x<w.hi) (hy : y<w.hi) : bits ((x : ℤ)-y) ≤ (w.env 0).width := by
  change ((x : ℤ)-y).natAbs.size ≤ w.width+(max w.hi 0).size+2
  rw [Nat.max_zero]
  have le : ((x : ℤ)-y).natAbs ≤ w.hi := by omega
  have := Nat.size_le_size le
  omega

theorem differenceP (w : Window) (x y : ℕ) (high : 256<w.hi) (hx : x<w.hi) (hy : y<w.hi) :
    PRule w (MV.op (.sub 152 152 153)) {152} [reg 152 x,reg 153 y] [scalar 152 ((x : ℤ)-y)] 1 := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
  obtain ⟨h1,h2⟩ := h
  refine ⟨evalBlock [.sub 152 152 153] u,1,?_,le_rfl,?_,?_⟩
  · exact Steps.atom (.sub 152 152 153) (by simp [Named.Op.lower]) (by
      simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h1,h2]
      window_close)
  · exact evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress])
  · simp [SlideMemory.known_cons,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h1,h2]

theorem clipP (w : Window) (x y : ℕ) (high : 256<w.hi) (hx : x<w.hi) (hy : y<w.hi) :
    PRule w (.ifPos 152 .skip (MV.op (.const 152 0))) {152,ctl} [scalar 152 ((x : ℤ)-y)] [reg 152 (x-y)] 4 := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,SlideMemory.scalar_holds] at h
  have word : bits (u (152 : Fin 256).val) ≤ (w.env 0).width := by
    change bits (u 152) ≤ _; rw [h]; exact bitsDiff hx hy
  have reg : ctl<w.hi := by change 256<w.hi; exact high
  by_cases lt : y<x
  · have pos : 0<u (152 : Fin 256).val := by change 0<u 152; rw [h]; omega
    refine ⟨u,1+0,Steps.ifTrue pos reg word (Steps.skip w u),by omega,SameOutside.refl _ _,?_⟩
    simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,SlideMemory.reg,SlideMemory.scalar_holds]
    rw [h]; omega
  · have off : ¬0<u (152 : Fin 256).val := by change ¬0<u 152; rw [h]; omega
    have lit := Steps.atom (w := w) (m := u) (Named.Op.const (152 : Fin 256) 0) (by simp [Named.Op.lower]) (by
      simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands]
      window_close)
    refine ⟨_,1+1+2,Steps.ifFalse off reg word lit,le_rfl,?_,?_⟩
    · intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
      simp [Finsupp.update_apply,Named.Op.lower,bank,Op.eval,hi.1,hi.2]
    · simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,SlideMemory.reg,SlideMemory.scalar_holds]
      simp [Finsupp.update_apply,Named.Op.lower,bank,Op.eval,show ctl=256 from rfl]
      omega

macro "nat_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals apply (SlideMemory.park_scalar ..).mpr <;>
    simp [show ctl=256 from rfl] <;> omega))
macro "nat_writes" : tactic => `(tactic| (intro i h; simp [show ctl=256 from rfl] at h ⊢; omega))

set_option hygiene false in local macro "stp2 " t:term : tactic =>
  `(tactic| (apply $t; (· nat_reads); (· nat_writes)))
theorem subNatP (w : Window) (fp dst a b x y : ℕ) (hp : 257<fp) (s1 : fp+a<w.hi) (s2 : fp+b<w.hi)
    (s3 : fp+dst<w.hi) (hx : x<w.hi) (hy : y<w.hi) :
    PRule w (SlideWorkspace.subNat dst a b) {152,153,155,256,fp+dst} [reg 3 fp,field fp a x,field fp b y]
      [field fp dst (x-y)] 14 := by
  apply beginP
  refine PFrag.fee (f := 3+(3+(1+(4+(3+0))))) ?_ (by norm_num)
  stp2 advanceP (loadP w fp a x 152 hp s1 hx)
  stp2 advanceP (loadP w fp b y 153 hp s2 hy)
  stp2 advanceP (differenceP w x y (by omega) hx hy)
  stp2 advanceP (clipP w x y (by omega) hx hy)
  stp2 advanceP (storeP w fp dst (x-y) 152 (by decide) hp s3 (by omega))
  exact finishP (by nat_reads)

/-! ### The round composition -/

/-- The six numerical and child transactions of round j at layout c, each
run in the caller's public window with an explicit count. They are the
statements of `blockFrame`, `selectFrame`, `fullInstall`, `embedRule`,
`applyFrame` and `suffixFrame` used by `columnRun`, read in that window. -/
structure RoundPieces (queryText shortText : Text) {n} (B : RationalBasis n) (j : Fin n)
    (c : ColumnLayout n (n-j.val)) (w : Window) (selTop insTop : ℕ) (fees : Fin 6 → ℕ) : Prop where
  project : PRule w (SlideMatrices.blockMatrix 0 1 2 6 18 19)
    (SlideMemory.blockArea c.fp c.work n n (n-j.val) c.projection)
    [reg 3 c.fp,field c.fp 0 n,field c.fp 1 n,field c.fp 2 c.packet,field c.fp 6 j.val,field c.fp 18 (n-j.val),
      field c.fp 19 c.projection,field c.fp 11 c.work,SlideMemory.basis c.packet B]
    [SlideMemory.basis c.projection (C5.block B j.val (n-j.val))] (fees 0)
  select : PRule w (selectCode queryText shortText)
    (selectArea c.fp c.work c.record c.coeff (n-j.val) selTop)
    (selectInputs (C5.block B j.val (n-j.val)) c.fp c.work c.projection c.record c.coeff)
    [reg 3 c.fp,SlideMemory.coeff c.coeff (selectCoeff (C5.block B j.val (n-j.val))).out] (fees 1)
  install : PRule w installChange (installArea c.fp c.work insTop)
    (installInputs (C5.block B j.val (n-j.val)) (selectCoeff (C5.block B j.val (n-j.val))).out
      c.fp c.work c.projection c.coeff)
    [reg 3 c.fp,field c.fp 29 (SlidePort.outputBase c.work n (n-j.val)),
      change (SlidePort.outputBase c.work n (n-j.val)) (chosenChange B j)] (fees 2)
  embed : PRule w embedChange (SlideDescriptors.bank ∪ Finset.Ico c.embed (c.embed+2*(n*n)))
    [reg 3 c.fp,field c.fp 0 n,field c.fp 1 n,field c.fp 29 (SlidePort.outputBase c.work n (n-j.val)),
      field c.fp 6 j.val,field c.fp 18 (n-j.val),field c.fp 22 c.embed,
      change (SlidePort.outputBase c.work n (n-j.val)) (chosenChange B j)]
    [change c.embed (C5.embed (d := n) j.val (chosenChange B j))] (fees 3)
  apply : PRule w (SlideMatrices.applyChange 0 1 2 22 23) (SlideMemory.applyArea c.multiply)
    (SlideMemory.applyInputs c.multiply 0 1 2 22 23 B (C5.embed (d := n) j.val (chosenChange B j)))
    [SlideMemory.basis c.multiply.out (lifted B j)] (fees 4)
  suffix : PRule w (suffixPass 23 6) (suffixArea c.fp c.work n c.packet)
    [reg 3 c.fp,field c.fp 0 n,field c.fp 1 n,field c.fp 23 c.matrix,field c.fp 6 j.val,field c.fp 2 c.packet,
      field c.fp 11 c.work,SlideMemory.basis c.matrix (lifted B j)]
    [SlideMemory.basis c.packet (reduceSuffix (lifted B j) j.val)] (fees 5)

/-- Count of the round with the four checked guard/cursor steps. -/
def roundFee (fees : Fin 6 → ℕ) : ℕ :=
  14+(fees 0+(fees 1+(fees 2+(fees 3+(fees 4+(fees 5+(8+(14+(3+0)))))))))

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· top_round_reads); (· intro i h; top_round_bounds)))
theorem columnPublic (queryText shortText : Text) {n} (B : RationalBasis n) (j : Fin n)
    (c : ColumnLayout n (n-j.val)) (w : Window) (selTop insTop hi : ℕ) (fees : Fin 6 → ℕ)
    (pieces : RoundPieces queryText shortText B j c w selTop insTop fees)
    (sel : selTop ≤ hi) (ins : insTop ≤ hi) (proj : SlideBlock.limit c.work n n (n-j.val) ≤ hi)
    (mul : LLL.limit c.work n n ≤ hi) (suffix : SizePass.limit c.work n n ≤ hi) (work : c.work ≤ hi)
    (top : c.work<w.hi) :
    PRule w (roundCode queryText shortText) (columnArea c hi)
      (columnInputs c j.val B) (columnOutputs c j B) (roundFee fees) := by
  have pHi := c.above; have pEnd := c.packetEnd; have fEnd := c.frameEnd
  have mEnd : c.projection+2*(n*(n-j.val)) ≤ c.record := c.projectEnd
  have rEnd := c.recordEnd; have zEnd : c.coeff+(n-j.val) ≤ c.embed := c.coeffEnd
  have eEnd := c.embedEnd; have cEnd := c.matrixEnd
  have fpHi : 257<c.fp := by omega
  have frameEnd : c.fp+96 ≤ c.work := by omega
  have upHigh : c.work+96 ≤ SlidePort.outputBase c.work n (n-j.val) := by
    dsimp [SlidePort.outputBase,SlidePort.coeffBase,SlidePort.changeBase,SlidePort.basisBase,SlideCalls.frameWords]; omega
  have nn := Nat.le_mul_self n
  have jn := j.isLt
  unfold columnOutputs roundFee
  rw [round_out B j]
  apply beginP
  stp advanceP (subNatP w c.fp 18 1 6 n j.val fpHi (by omega) (by omega) (by omega) (by omega) (by omega))
  stp advanceP pieces.project
  stp advanceP pieces.select
  stp advanceP pieces.install
  stp advanceP pieces.embed
  stp advanceP pieces.apply
  stp advanceP pieces.suffix
  stp advanceP (offsetP w c.fp 6 6 j.val 1 fpHi (by omega) (by omega) (by omega))
  stp advanceP (subNatP w c.fp 18 1 6 n (j.val+1) fpHi (by omega) (by omega) (by omega) (by omega)
    (by omega))
  stp advanceP (loadP w c.fp 18 (n-(j.val+1)) 9 fpHi (by omega) (by omega))
  exact finishP (by top_round_reads)

/-- Round j as a public phase of the kernel loop, at the actual root layout. -/
theorem roundPublic (queryText shortText : Text) {a : Input} (A : RationalBasis a.n) (w : Window)
    (sz : sized w a 2 (wordsB A)) (j : Fin a.n) (selTop insTop : ℕ) (fees : Fin 6 → ℕ)
    (pieces : RoundPieces queryText shortText (rounds A j.val).out j
      (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)) w selTop insTop fees)
    (sel : selTop ≤ w.hi) (ins : insTop ≤ w.hi) :
    Phase w (roundCode queryText shortText)
      (RoundState w A j.val) (RoundState w A (j.val+1)) (roundFee fees) := by
  have space := sz.1
  rw [BasisPacket.payload_length] at space
  have hi := w.above
  set fp := frameBase w a.n with hfp
  have fpEq : fp=w.ptr+BasisPacket.length a.n+1 := rfl
  have len : BasisPacket.length a.n=1+2*a.n*a.n := rfl
  have num := numericRoom fp a.n a.S
  have base := rootWords fp a.n
  have dn : a.n*(a.n-j.val) ≤ a.n*a.n := Nat.mul_le_mul_left _ (Nat.sub_le ..)
  have lim : LLL.limit (workBase fp a.n) a.n a.n=workBase fp a.n+4+14*a.n+12*(a.n*a.n) := by
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU
      SizePass.baseC Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG
    ring
  have szl : SizePass.limit (workBase fp a.n) a.n a.n=workBase fp a.n+4+6*a.n+8*(a.n*a.n) := by
    unfold SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC Gram.limit Gram.baseT Gram.baseQ
      Gram.baseV Gram.baseS Gram.baseG
    ring
  have bl : SlideBlock.limit (workBase fp a.n) a.n a.n (a.n-j.val)=
      workBase fp a.n+4+4*a.n+4*(a.n*a.n)+2*(a.n*(a.n-j.val)) := by
    unfold SlideBlock.limit SlideBlock.target Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG
    ring
  let c := columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)
  have cw : c.work=workBase fp a.n := rfl
  have rule := columnPublic queryText shortText (rounds A j.val).out j c w selTop insTop w.hi fees pieces sel ins
    (by rw [cw]; omega) (by rw [cw]; omega) (by rw [cw]; omega) (by rw [cw]; omega) (by rw [cw]; omega)
  intro u h
  obtain ⟨v,k,st,bk,fr,out⟩ := rule u (columnReady j h)
  have inside : columnArea c w.hi⊆footprint w := by
    intro i hm
    have cp : c.packet=w.ptr+2 := rfl
    have cf : c.fp=fp := rfl
    have cj : c.projection=projectBase fp := rfl
    simp only [columnArea,footprint,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,
      Finset.mem_range,cp,cf,cj,projectBase,SlideCalls.frameWords] at hm ⊢
    omega
  exact ⟨v,k,st,bk,fr.mono inside,columnPost j h w.hi fr out⟩

/-- The last cut-0 pass at the actual root layout, read in the public window. -/
def FinalPiece {a : Input} (A : RationalBasis a.n) (w : Window) (F : ℕ) : Prop :=
  PRule w (suffixPass 2 40) (suffixArea (frameBase w a.n) (workBase (frameBase w a.n) a.n) a.n (w.ptr+2))
    [reg 3 (frameBase w a.n),field (frameBase w a.n) 0 a.n,field (frameBase w a.n) 1 a.n,
      field (frameBase w a.n) 2 (w.ptr+2),field (frameBase w a.n) 40 0,field (frameBase w a.n) 2 (w.ptr+2),
      field (frameBase w a.n) 11 (workBase (frameBase w a.n) a.n),SlideMemory.basis (w.ptr+2) (rounds A a.n).out]
    [SlideMemory.basis (w.ptr+2) (reduceSuffix (rounds A a.n).out 0)] F

theorem finalPublic {a : Input} (A : RationalBasis a.n) (w : Window) (sz : sized w a 2 (wordsB A)) (F : ℕ)
    (piece : FinalPiece A w F) :
    Phase w (suffixPass SlideCalls.B SlideCalls.zeroSlot) (RoundState w A a.n)
      (PacketData w (wordsB (C5.runReduction A).out)) F := by
  let n := a.n
  let fp := frameBase w n
  let p := workBase fp n
  let ptr := w.ptr+2
  have hf : 257<fp := by have := w.above; dsimp [fp,frameBase]; omega
  have cap : fp+96 ≤ p := privateStart fp n
  have endB : ptr+2*(n*n)=fp := packetEnd w n
  have num : p ≤ SizePass.limit p n n := by
    dsimp [SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,
      Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have high := w.above
  let b := (C5.rounds A n).out
  have ready (u : Memory) (h : RoundState w A n u) :
      SlideMemory.Known [reg 3 fp,field fp 0 n,field fp 1 n,field fp 2 ptr,field fp 40 0,
        field fp 2 ptr,field fp 11 p,SlideMemory.basis ptr b] u := by
    simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds,
      SlideMemory.basis_holds]
    have getCell (slot value : ℕ) (mem : (slot,value)∈rootFields w a.n n) : u (fp+slot)=(value : ℤ) :=
      h.fields (slot,value) mem
    refine ⟨h.frame,?_,?_,?_,?_,?_,?_,SlideWire.fromPairs b ptr u h.basis⟩
    all_goals apply getCell <;> simp [rootFields,SlideCalls.rows,SlideCalls.rank,SlideCalls.B,
      SlideCalls.zeroSlot,SlideCalls.cursor,n,fp,p,ptr]
  have fit : sized w a 2 (wordsB a.B) := by
    simpa only [sized,Window.fits,BasisPacket.payload_length] using sz
  intro u h
  obtain ⟨v,k,st,bk,fr,out⟩ := piece u (ready u h)
  refine ⟨v,k,st,bk,fr.mono (finalFrame fit),?_⟩
  have kept (i : ℕ) (small : i < 10 ∨ i=257 ∨ i=w.ptr ∨ i=w.ptr+1) : v i=u i := by
    apply fr
    have e2 : w.ptr+2+2*(a.n*a.n)=frameBase w a.n := packetEnd w a.n
    have c2 : frameBase w a.n+96 ≤ workBase (frameBase w a.n) a.n := privateStart _ _
    have n2 : workBase (frameBase w a.n) a.n ≤ SizePass.limit (workBase (frameBase w a.n) a.n) a.n a.n := by
      dsimp [SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,
        Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
    simp only [suffixArea,SlideDescriptors.bank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_Ico]
    omega
  apply (BasisPacket.packetData_iff _).mpr
  refine ⟨⟨(kept _ (by simp)).trans h.header.base,(kept _ (by simp)).trans h.header.brkReg,
    (kept _ (by simp)).trans h.header.top,(kept _ (by simp)).trans h.header.brk,h.header.room,
    (kept _ (by simp)).trans h.header.head,(kept _ (by simp)).trans h.header.dim⟩,?_⟩
  rw [final_out]; exact fun i j => (SlideWire.toPairs _ _ _ out.1) i j

/-! ### The row from the public pieces -/

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top

namespace LinftySVP.Layered.Main.Impl.ReduceBasis
open Algorithm Structured Kit C5 Assembly

end LinftySVP.Layered.Main.Impl.ReduceBasis
