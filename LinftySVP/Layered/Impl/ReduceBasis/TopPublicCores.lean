import LinftySVP.Layered.Impl.ReduceBasis.TopPublicV2
import LinftySVP.Layered.Impl.ReduceBasis.TopPublicSuffix

/-! The v2 row with the two suffix transactions opened: each suffix pass
(every round and the last one) is reduced to its size-reduction core, and
the round-boundary widths are already proved. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 Assembly
open SlideMemory (reg field)

/-- The five other transactions of round j, as in `RoundPieces`. -/
structure FivePieces (queryText shortText : Text) {n} (B : RationalBasis n) (j : Fin n)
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
      SlideMemory.change (SlidePort.outputBase c.work n (n-j.val)) (chosenChange B j)] (fees 2)
  embed : PRule w embedChange (SlideDescriptors.bank ∪ Finset.Ico c.embed (c.embed+2*(n*n)))
    [reg 3 c.fp,field c.fp 0 n,field c.fp 1 n,field c.fp 29 (SlidePort.outputBase c.work n (n-j.val)),
      field c.fp 6 j.val,field c.fp 18 (n-j.val),field c.fp 22 c.embed,
      SlideMemory.change (SlidePort.outputBase c.work n (n-j.val)) (chosenChange B j)]
    [SlideMemory.change c.embed (C5.embed (d := n) j.val (chosenChange B j))] (fees 3)
  apply : PRule w (SlideMatrices.applyChange 0 1 2 22 23) (SlideMemory.applyArea c.multiply)
    (SlideMemory.applyInputs c.multiply 0 1 2 22 23 B (C5.embed (d := n) j.val (chosenChange B j)))
    [SlideMemory.basis c.multiply.out (lifted B j)] (fees 4)

/-- All remaining resource obligations of the v2 row, with every suffix pass
reduced to its size-reduction core and the lifted-basis width. -/
def CoresV2 (s : SlideOracleV2.Interface (@exactMV)) : Prop :=
  ∀ (a : Input) (w : Window) (A : RationalBasis a.n),
    (SlideTopV2.installed s).available (SlideTopV2.installed s).reduction (.reduceBasis A) w →
    sized w a 2 (wordsB A) →
    (∀ j : Fin a.n, ∃ (selTop insTop : ℕ) (fees : Fin 6 → ℕ),
      FivePieces (SlideQueryV2.code s) (MV.ChildText.short s.code) (rounds A j.val).out j
        (columnLayout w a.n (a.n-j.val) (Nat.sub_le ..)) w selTop insTop fees ∧
      SuffixCore w (lifted (rounds A j.val).out j) (frameBase w a.n) (workBase (frameBase w a.n) a.n) 6 j.val
        (fees 5) ∧
      (∀ i, bits (SlideWire.word (lifted (rounds A j.val).out j) i) ≤ (w.env 0).width) ∧
      selTop ≤ w.hi ∧ insTop ≤ w.hi ∧
      roundFee (fun k => if k=5 then suffixFee a.n (fees 5) else fees k)+3 ≤ (oneRound (rounds A j.val).out j).work) ∧
    ∃ coreFee, SuffixCore w (rounds A a.n).out (frameBase w a.n) (workBase (frameBase w a.n) a.n) 40 0 coreFee ∧
      (∀ i, bits (SlideWire.word (reduceSuffix (rounds A a.n).out 0) i) ≤ (w.env 0).width) ∧
      enterSteps+suffixFee a.n coreFee+2 ≤
        arithmeticFee (width (rounds A a.n).out+width (reduceSuffix (rounds A a.n).out 0))

theorem pieces_of_cores (s : SlideOracleV2.Interface (@exactMV)) (h : CoresV2 s) : PiecesV2 s := by
  intro a w A hc sz
  have reach := SlideTopV2.reachable hc
  obtain ⟨each,coreFee,core,wideOut,last⟩ := h a w A hc sz
  refine ⟨fun j => ?_,suffixFee a.n coreFee,finalPiece_of_core A w sz reach coreFee core wideOut,last⟩
  obtain ⟨selTop,insTop,fees,five,sc,wideIn,sel,ins,paid⟩ := each j
  refine ⟨selTop,insTop,fun k => if k=5 then suffixFee a.n (fees 5) else fees k,
    ⟨five.project,five.select,five.install,five.embed,five.apply,?_⟩,sel,ins,paid⟩
  simpa using roundSuffix_of_core A w sz reach j (fees 5) sc wideIn

theorem phasesV2_of_cores (s : SlideOracleV2.Interface (@exactMV)) (h : CoresV2 s) : SlideTopV2.PublicPhases s :=
  phasesV2_of_pieces s (pieces_of_cores s h)

theorem concreteV2_of_cores (s : SlideOracleV2.Interface (@exactMV)) (eqCode : s.code=exactText)
    (h : CoresV2 s) : ∃ row : SlotCert concreteImage .reduceBasis, AtSelected concreteImage .reduceBasis row :=
  SlideTopV2.concreteOfPhases s eqCode (phasesV2_of_cores s h)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
