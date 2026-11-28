import LinftySVP.Layered.Impl.ReduceBasis.SlideOraclePortsV2
import LinftySVP.Layered.Impl.ReduceBasis.TopPublicPlan

/-! The exact text consumed by ctop and its resource hypotheses in the
public window. The phase constructor produces a single row for every selector
and prices that same row at the frozen selection. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTopV2
open Algorithm Structured Model Kit ArrayKernel C5 Assembly Preprocessing
open Algorithm.LinkedBounds (PrefixBounds)
open SlideOracleV2 (extra)

def code (s : SlideOracleV2.Interface (@exactMV)) : Text :=
  Top.kernel (SlideQueryV2.code s) (MV.ChildText.short s.code)

abbrev installed (s : SlideOracleV2.Interface (@exactMV)) := image₄ (PendingCode₄.mk (code s))

theorem concrete_code (s : SlideOracleV2.Interface (@exactMV)) (h : s.code = exactText) :
    code s = ReduceBasis.reduceBasis := by
  unfold code SlideQueryV2.code
  rw [h]; rfl

/-- Sufficient bounds for a top-level direct call. The complete finite
area used by the borrowed-pointer copy fits in the same page as its budget. -/
def RelativeCall {m d} {o : Oracle} (s : SlideOracleV2.Interface o)
    (a : Input) (p : ℕ) (B : Mat m d) : Prop :=
  (s.area p B).hi ≤ p+page a.n a.S ∧ Top.RelativeBudget a p (s.budget p B)

def DirectPlacements (s : SlideOracleV2.Interface (@exactMV)) : Prop :=
  ∀ (a : Input) (A : RationalBasis a.n), Top.ReachableRequest a A →
    ∀ j : Fin a.n, a.n-j.val < 64 → ∀ p : ℕ, 257 < p →
      RelativeCall s a p (Top.projectedBlock (rounds A j.val).out j)

theorem reachable {s : SlideOracleV2.Interface (@exactMV)} {a : Input} {w : Window} {A : RationalBasis a.n}
    (hc : (installed s).available (installed s).reduction (.reduceBasis A) w) : Top.ReachableRequest a A :=
  ⟨hc.1.2.1,hc.1.2.2⟩

/-- The relative short-return witness bounds the very top and budget
used by ShortPath. A separately padded budget cannot discharge this premise. -/
def RelativeShort {m d} {o : Oracle} (s : SlideOracleV2.Interface o) (a : Input)
    (fp : ℕ) (B : Mat m d) (k : ℕ) : Prop :=
  ∃ top b, top ≤ fp+page a.n a.S ∧ Top.RelativeBudget a fp b ∧
    SlideOracleV2.ShortPath s.code fp (SlideOracleV2.shortArgs B k) (shortVia o B k) top b

def ShortPlacements (s : SlideOracleV2.Interface (@exactMV)) : Prop :=
  ∀ (a : Input) (A : RationalBasis a.n), Top.ReachableRequest a A →
    ∀ j : Fin a.n, 64 ≤ a.n-j.val → ∀ fp : ℕ, 257 < fp →
      RelativeShort s a fp (Top.projectedBlock (rounds A j.val).out j) (blockLength (a.n-j.val))

theorem short_in_window (s : SlideOracleV2.Interface (@exactMV)) {a : Input} {w : Window} {A : RationalBasis a.n}
    (sz : sized w a 2 (wordsB A)) (j : Fin a.n) (large : 64 ≤ a.n-j.val) :
    let fp := Top.workBase (Top.frameBase w a.n) a.n
    let B := Top.projectedBlock (rounds A j.val).out j
    RelativeShort s a fp B (blockLength (a.n-j.val)) →
      ∃ top b, top ≤ w.hi ∧ b.fits w ∧
        SlideOracleV2.ShortPath s.code fp (Top.shortArgs B) (selectCoeff B) top b := by
  rintro fp B ⟨top,b,hi,rel,path⟩
  rw [show selectCoeff B = shortVia (@exactMV) B (blockLength (a.n-j.val)) from ite_eq_right (by omega)]
  exact ⟨top,b,hi.trans (Top.childRoom sz),Top.childFits sz rel,path⟩

def PublicPhases (s : SlideOracleV2.Interface (@exactMV)) : Prop :=
  ∀ (a : Input) (w : Window) (A : RationalBasis a.n),
    (installed s).available (installed s).reduction (.reduceBasis A) w → sized w a 2 (wordsB A) →
    ∃ (E F : ℕ) (fees : ℕ → ℕ),
      Top.Phase w Top.enter (fun u => holds ((Request.reduceBasis A).input w) u) (Top.RoundState w A 0) E ∧
      (∀ j : Fin a.n, Top.Phase w (Top.roundCode (SlideQueryV2.code s) (MV.ChildText.short s.code))
        (Top.RoundState w A j.val) (Top.RoundState w A (j.val+1)) (fees j.val) ∧
        fees j.val+3 ≤ (oneRound (rounds A j.val).out j).work) ∧
      Top.Phase w (Top.suffixPass SlideCalls.B SlideCalls.zeroSlot) (Top.RoundState w A a.n)
        (PacketData w (wordsB (runReduction A).out)) F ∧
      E+F+2 ≤ arithmeticFee (width (rounds A a.n).out+width (reduceSuffix (rounds A a.n).out 0))

theorem kernel_phase {s : SlideOracleV2.Interface (@exactMV)} (phases : PublicPhases s)
    {a : Input} {w : Window} (A : RationalBasis a.n)
    (hc : (installed s).available (installed s).reduction (.reduceBasis A) w) (sz : sized w a 2 (wordsB A)) :
    Top.Phase w (code s) (fun u => holds ((Request.reduceBasis A).input w) u)
      (PacketData w (wordsB (runReduction A).out)) (runReduction A).work := by
  obtain ⟨E,F,fees,start,each,finish,pay⟩ := phases a w A hc sz
  exact Top.kernelPath A w _ _ E F fees start (fun j => (each j).1) finish
    (Top.pooled_of_rounds A E F fees (fun j => (each j).2) pay)

private def realization (s : SlideOracleV2.Interface (@exactMV)) (phases : PublicPhases s)
    (r : Reduction) (sm : SmallSolution (installed s).cutoff.value) (a : Input) (w : Window)
    (A : RationalBasis a.n) (hc : (installed s).available r (.reduceBasis A) w) :
    Realization (code s) (protocol r sm a w (.reduceBasis A)) w
      (fun _ => (runReduction A).out) (fun _ => (runReduction A).work) where
  ceiling := (runReduction A).work
  paths u entry := by
    obtain ⟨_,pre⟩ := entry
    have sz : sized w a 2 (wordsB A) := by obtain ⟨_,sz,_⟩ := pre; exact sz
    obtain ⟨v,k,path,paid,frame,out⟩ := kernel_phase phases A hc sz u pre
    exact ⟨v,k,path,paid,fun _ _ input => ⟨replaceSlice input (fun _ h => packet_domain h.2) frame out.packet,paid⟩⟩

def rowOfPhases (s : SlideOracleV2.Interface (@exactMV)) (phases : PublicPhases s) : SlotCert (installed s) .reduceBasis
  | r,sm,a,w,.reduceBasis A,hc => (realization s phases r sm a w A hc).certificate

theorem selectedOfPhases (s : SlideOracleV2.Interface (@exactMV)) (phases : PublicPhases s) :
    AtSelected (installed s) .reduceBasis (rowOfPhases s phases) := by
  intro a w q hc L _
  cases q with
  | reduceBasis A =>
    apply (realization s phases _ _ a w A hc).contract L (fun _ => rfl)
    intro Y u post; exact Adapters.readBasis_of_packet _ _ _ (packet_unique _ _ _ post)

theorem concreteOfPhases (s : SlideOracleV2.Interface (@exactMV)) (eqCode : s.code = exactText)
    (phases : PublicPhases s) :
    ∃ row : SlotCert concreteImage .reduceBasis, AtSelected concreteImage .reduceBasis row := by
  have eqImage : installed s = concreteImage :=
    congrArg (fun t => image₄ (PendingCode₄.mk t)) (concrete_code s eqCode)
  rw [←eqImage]
  exact ⟨rowOfPhases s phases,selectedOfPhases s phases⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTopV2
