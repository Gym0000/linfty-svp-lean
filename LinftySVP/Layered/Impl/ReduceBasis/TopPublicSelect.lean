import LinftySVP.Layered.Impl.ReduceBasis.TopFinalWidth

/-! The selection glue of a round in the public window: the dimension test
and the branch. Only the chosen branch (direct query below 64, standalone
shortVia frame otherwise) remains as a public rule. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26 Assembly
open SlideMemory (Slice Known Journal reg field scalar)

theorem signBlockP (w : Window) (d : ℕ) (high : 256<w.hi) (db : d<w.hi) :
    PRule w (Layered.block [.const 141 64,.sub 141 141 140]) {141} [reg 140 d] [scalar 141 (64-(d : ℤ))] 2 := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
  refine ⟨evalBlock [.const 141 64,.sub 141 141 140] u,2,Steps.block _ ?_,le_rfl,?_,?_⟩
  · simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,Op.eval,
      Finsupp.update_apply,h]
    (repeat' apply And.intro) <;> first
      | omega
      | exact abBelow (by omega)
      | exact bitsBelow (x := 64) (by omega)
      | exact abBelow db
  · exact evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress])
  · simp [SlideMemory.known_cons,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h]

/-- The public `branchFrame`: the dimension test and the branch around the
chosen child transaction. -/
theorem selectP_of_branch (w : Window) {m d} (B : Mat m d) (fp cp src rp dst hi f : ℕ) (q t : Text)
    (hf : 257<fp) (sh : 257<src) (dh : 257<dst) (room : fp+96<w.hi) (db : d<w.hi)
    (branch : PRule w (if d<64 then directQuery q else shortCall t) (selectArea fp cp rp dst d hi)
      (selectInputs B fp cp src rp dst) [reg 3 fp,SlideMemory.coeff dst (selectCoeff B).out] f) :
    PRule w (selectCode q t) (selectArea fp cp rp dst d hi) (selectInputs B fp cp src rp dst)
      [reg 3 fp,SlideMemory.coeff dst (selectCoeff B).out] (3+(2+((1+f+2)+0))) := by
  let D := selectArea fp cp rp dst d hi
  let inputs := selectInputs B fp cp src rp dst
  have safe : SlideMemory.Safe ({155,140,141} : Finset ℕ) inputs := by
    simp only [inputs,selectInputs,SlideMemory.safe_cons,SlideMemory.safe_nil,and_true]
    repeat' apply And.intro
    all_goals first | (apply (SlideMemory.park_scalar ..).mpr; simp <;> omega)
                    | (apply SlideMemory.park_plane; intro i _ _; simp; omega)
  have high : 256<w.hi := by omega
  have hctl : ctl<w.hi := by change 256<w.hi; exact high
  have inD : ({155,140,141} : Finset ℕ)⊆D := by
    intro i h; simp only [D,selectArea,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union,Finset.mem_Ico] at *
    omega
  intro u hu
  have hu' : Known [reg 3 fp,field fp 18 d] u := by
    apply SlideMemory.known_of_subset _ hu
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> simp [inputs,selectInputs]
  obtain ⟨v1,k1,s1,b1,f1,o1⟩ := loadP w fp 18 d 140 hf (by omega) db u hu'
  obtain ⟨v2,k2,s2,b2,f2,o2⟩ := signBlockP w d high db v1 o1
  have fr12 : SameOutside ({155,140,141} : Finset ℕ) u v2 :=
    (f1.mono (by intro i h; simp at h ⊢; omega)).trans (f2.mono (by intro i h; simp at h ⊢; omega))
  have in2 : Known inputs v2 := SlideMemory.transport safe fr12 hu
  have flag : v2 (141 : Fin 256).val=64-(d : ℤ) := (SlideMemory.scalar_holds ..).mp o2.1
  have word : bits (v2 (141 : Fin 256).val) ≤ (w.env 0).width := by
    rw [flag]; exact bitsDiff (x := 64) (by omega) db
  by_cases lt : d<64
  · rw [if_pos lt] at branch
    obtain ⟨v3,k3,s3,b3,f3,o3⟩ := branch v2 in2
    refine ⟨v3,k1+(k2+((1+k3)+0)),s1.seq (s2.seq ((Steps.ifTrue (by rw [flag]; omega) hctl word s3).seq
      (Steps.skip w v3))),by omega,?_,o3⟩
    exact (fr12.mono inD).trans f3
  · rw [if_neg lt] at branch
    obtain ⟨v3,k3,s3,b3,f3,o3⟩ := branch v2 in2
    refine ⟨v3.update ctl 1,k1+(k2+((1+k3+2)+0)),s1.seq (s2.seq ((Steps.ifFalse (by rw [flag]; omega) hctl word s3).seq
      (Steps.skip w _))),by omega,?_,?_⟩
    · exact (fr12.mono inD).trans (f3.update (by simp [D,selectArea,show ctl=256 from rfl]) 1)
    · have o3' := o3
      simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true] at o3' ⊢
      obtain ⟨r3,c3⟩ := o3'
      refine ⟨?_,?_⟩
      · simp only [SlideMemory.reg,SlideMemory.scalar_holds] at r3 ⊢
        rw [Finsupp.update_apply,if_neg (by decide : (3:ℕ)≠ctl)]; exact r3
      · refine fun i => ?_
        have := c3 i
        change (v3.update ctl 1) (dst+i.val)=_
        rw [Finsupp.update_apply,if_neg (by change dst+i.val≠256; omega)]
        exact this

/-- `FivePieces` with the selection glue opened: only the chosen branch of
round j remains, as a public rule. -/
structure BranchPieces (queryText shortText : Text) {n} (B : RationalBasis n) (j : Fin n)
    (c : ColumnLayout n (n-j.val)) (w : Window) (selTop insTop : ℕ) (fees : Fin 6 → ℕ) : Prop where
  project : PRule w (SlideMatrices.blockMatrix 0 1 2 6 18 19)
    (SlideMemory.blockArea c.fp c.work n n (n-j.val) c.projection)
    [reg 3 c.fp,field c.fp 0 n,field c.fp 1 n,field c.fp 2 c.packet,field c.fp 6 j.val,field c.fp 18 (n-j.val),
      field c.fp 19 c.projection,field c.fp 11 c.work,SlideMemory.basis c.packet B]
    [SlideMemory.basis c.projection (C5.block B j.val (n-j.val))] (fees 0)
  branch : PRule w (if n-j.val<64 then directQuery queryText else shortCall shortText)
    (selectArea c.fp c.work c.record c.coeff (n-j.val) selTop)
    (selectInputs (C5.block B j.val (n-j.val)) c.fp c.work c.projection c.record c.coeff)
    [reg 3 c.fp,SlideMemory.coeff c.coeff (selectCoeff (C5.block B j.val (n-j.val))).out] (fees 1)
  install : PRule w installChange (installArea c.fp c.work insTop)
    (installInputs (C5.block B j.val (n-j.val)) (selectCoeff (C5.block B j.val (n-j.val))).out
      c.fp c.work c.projection c.coeff)
    [reg 3 c.fp,field c.fp 29 (SlidePort.outputBase c.work n (n-j.val)),
      SlideMemory.change (SlidePort.outputBase c.work n (n-j.val)) (chosenChange B j)] (fees 2)
  embed : PRule w embedChange (SlideDescriptors.bank ∪ Finset.Ico c.embed (c.embed+2*(n*n)))
    [reg 3 c.fp,field c.fp 0 n,field c.fp 1 n,field c.fp 29 (SlidePort.outputBase c.work n (n-j.val)),
      field c.fp 6 j.val,field c.fp 18 (n-j.val),field c.fp 22 c.embed,
      SlideMemory.change (SlidePort.outputBase c.work n (n-j.val)) (chosenChange B j)]
    [SlideMemory.change c.embed (C5.embed (d := n) j.val (chosenChange B j))] (fees 3)
  apply : PRule w (SlideMatrices.applyChange 0 1 2 22 23) (SlideMemory.applyArea c.multiply)
    (SlideMemory.applyInputs c.multiply 0 1 2 22 23 B (C5.embed (d := n) j.val (chosenChange B j)))
    [SlideMemory.basis c.multiply.out (lifted B j)] (fees 4)

theorem five_of_branch {queryText shortText : Text} {n} {B : RationalBasis n} {j : Fin n}
    {c : ColumnLayout n (n-j.val)} {w : Window} {selTop insTop : ℕ} {fees : Fin 6 → ℕ}
    (room : c.fp+96<w.hi) (nb : n<w.hi)
    (h : BranchPieces queryText shortText B j c w selTop insTop fees) :
    FivePieces queryText shortText B j c w selTop insTop (fun k => if k=1 then 3+(2+((1+fees 1+2)+0)) else fees k) := by
  have pHi := c.above; have pEnd := c.packetEnd; have fEnd := c.frameEnd
  have mEnd := c.projectEnd; have rEnd := c.recordEnd; have zEnd := c.coeffEnd
  refine ⟨h.project,?_,h.install,h.embed,h.apply⟩
  simpa using selectP_of_branch w (C5.block B j.val (n-j.val)) c.fp c.work c.projection c.record c.coeff selTop
    (fees 1) queryText shortText (by omega) (by omega) (by omega) room (by omega) h.branch

/-- The v2 row with the selection glue and every suffix pass opened. -/
def CoresV3 (s : SlideOracleV2.Interface (@exactMV)) : Prop :=
  ∀ (a : Input) (w : Window) (A : RationalBasis a.n),
    (SlideTopV2.installed s).available (SlideTopV2.installed s).reduction (.reduceBasis A) w →
    sized w a 2 (wordsB A) →
    (∀ j : Fin a.n, ∃ (selTop insTop : ℕ) (fees : Fin 6 → ℕ),
      BranchPieces (SlideQueryV2.code s) (MV.ChildText.short s.code) (rounds A j.val).out j
        (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)) w selTop insTop fees ∧
      SuffixCore w (lifted (rounds A j.val).out j) (frameBase w a.n) (workBase (frameBase w a.n) a.n) 6 j.val
        (fees 5) ∧
      (∀ i, bits (SlideWire.word (lifted (rounds A j.val).out j) i) ≤ (w.env 0).width) ∧
      selTop ≤ w.hi ∧ insTop ≤ w.hi ∧
      roundFee (fun k => if k=5 then suffixFee a.n (fees 5) else if k=1 then 3+(2+((1+fees 1+2)+0)) else fees k)+3 ≤
        (oneRound (rounds A j.val).out j).work) ∧
    ∃ coreFee, SuffixCore w (rounds A a.n).out (frameBase w a.n) (workBase (frameBase w a.n) a.n) 40 0 coreFee ∧
      enterSteps+suffixFee a.n coreFee+2 ≤
        arithmeticFee (C5.width (rounds A a.n).out+C5.width (reduceSuffix (rounds A a.n).out 0))

theorem cores'_of_cores3 (s : SlideOracleV2.Interface (@exactMV)) (h : CoresV3 s) : CoresV2' s := by
  intro a w A hc sz
  obtain ⟨each,coreFee,core,last⟩ := h a w A hc sz
  refine ⟨fun j => ?_,coreFee,core,last⟩
  obtain ⟨selTop,insTop,fees,br,sc,wide,sel,ins,paid⟩ := each j
  have room := childRoom sz
  have base := rootWords (frameBase w a.n) a.n
  have nn := Nat.le_mul_self a.n
  have cf : (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)).fp=frameBase w a.n := rfl
  refine ⟨selTop,insTop,fun k => if k=1 then 3+(2+((1+fees 1+2)+0)) else fees k,
    five_of_branch (by rw [cf]; omega) (by omega) br,by simpa using sc,wide,sel,ins,?_⟩
  convert paid using 3
  funext k
  by_cases k5 : k=5
  · subst k5; simp
  · simp [k5]

theorem concreteV2_of_cores3 (s : SlideOracleV2.Interface (@exactMV)) (eqCode : s.code=exactText)
    (h : CoresV3 s) : ∃ row : SlotCert concreteImage .reduceBasis, AtSelected concreteImage .reduceBasis row :=
  concreteV2_of_cores' s eqCode (cores'_of_cores3 s h)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
