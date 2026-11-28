import LinftySVP.Layered.Impl.ReduceBasis.MVExactAskFrameV5
import LinftySVP.Layered.Impl.ReduceBasis.MVExactBasicControlsV5
import LinftySVP.Layered.Impl.ReduceBasis.MVExactQueryReturnV5

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ArrayAudit (facts)
open ConditionBank (code)

def smallVisitArgs {m d} (D : Mat m d) (fp rp src old pk : ℕ) :=
  smallQueryInput D fp rp src++[field fp 12 old,field fp 13 pk]
def callFrame {m d} (D : Mat m d) (fp rp old pk : ℕ) :=
  [field fp 0 m,field fp 55 d,field fp 12 old,field fp 13 pk,field fp 14 rp,field fp 16 0,
    field fp 51 (rp+5+d),field fp 52 (rp+5),field fp 76 rp,field fp 11 (askWork rp m d),
    SlideMemory.basis (rp+5+d) D]++askSaved fp
def smallPreBasic {m d} (D : Mat m d) (fp rp old pk : ℕ) :=
  let p := askWork rp m d
  (physicalCallWords fp rp (rp+5) p m d++SlideAsk.rankRegs p m d++[SlideMemory.basis p D])++callFrame D fp rp old pk
def smallAfterBasic {m d} (D : Mat m d) (fp rp old pk : ℕ) (u : Memory) :=
  let p := askWork rp m d
  Known (afterBasicArgs D fp rp p++callFrame D fp rp old pk) u ∧
    SlideOracle.Borrow (Mapped.basicArea p m d) d u ∧ SlideOracle.answer u d=(basicMV D).out
def entryChanges (fp rp m d : ℕ) := smallSetupWrites fp ∪ askPreparedWrites fp rp m d
def smallHeadChanges (fp rp m d : ℕ) := entryChanges fp rp m d ∪ (Mapped.basicArea (askWork rp m d) m d).cells

local macro "head_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; simp [askPreparedWrites,smallSetupWrites,Face.bankArea,askWork] <;> omega)
    | (apply park_plane; intro i lo hi; simp [askPreparedWrites,smallSetupWrites,Face.bankArea,askWork]; omega)))

private theorem before_small {m d} (D : Mat m d) (fp rp src old pk : ℕ) (hf : 257<fp)
    (fresh : fp+96 ≤ rp) (buf : Buffer fp rp src (2*(m*d))) :
    PaidRule (.seq (code (seqs smallSetupParts)) (code (seqs (SlideAsk.prepareTexts 0 55 20))))
      (entryChanges fp rp m d) (smallVisitArgs D fp rp src old pk) (smallPreBasic D fp rp old pk)
      (55+askSetupCost m d) := by
  have sh := buf.high
  have sf : src+2*(m*d) ≤ fp ∨ fp+96 ≤ src := buf.separated
  apply startPaid
  apply advancePaid (small_setup_uniform fp rp m d hf)
  · unfold smallVisitArgs smallQueryInput initialControls; head_reads
  · exact Finset.subset_union_left
  apply SlideInstall.keepPaid (tight_ask_setup D fp rp src hf fresh buf) Finset.subset_union_right
  · intro u h; apply Journal.read h
    unfold directAskArgs smallVisitArgs smallQueryInput initialControls smallReady askWork; head_reads
  · intro u v h fr out; apply Journal.read (Journal.record h fr out)
    simp only [smallPreBasic,smallVisitArgs,smallQueryInput,initialControls,smallReady,directAskReady,physicalCallWords,
      SlideAsk.rankRegs,callFrame,askSaved,askWork,List.cons_append,List.nil_append]
    head_reads

theorem small_head_kept {m d} (D : Mat m d) (fp rp src old pk : ℕ) (hf : 257<fp) (fresh : fp+96 ≤ rp)
    (buf : Buffer fp rp src (2*(m*d))) (ad : SlideOracleV2.Admissible D) (basic : SlideOracleV2.BasicResources)
    (protect : KeepsControls Mapped.basicCode (Represents (facts (Rank.seed (askWork rp m d) D)))) :
    let p := askWork rp m d
    let fee := (query (@basicMV) D).work+SlideOracleV2.extra D
    Paid (smallQueryHead Mapped.basicCode) (smallHeadChanges fp rp m d) (Known (smallVisitArgs D fp rp src old pk))
      (smallAfterBasic D fp rp old pk) ((55+askSetupCost m d)+fee) := by
  intro p fee
  let prov := SlideOracleV2.basicProvider basic
  have hp : 257<p := by dsimp [p,askWork]; omega
  have before := SlideInstall.keepPaid (before_small D fp rp src old pk hf fresh buf) (E := smallHeadChanges fp rp m d)
    Finset.subset_union_left (fun _ h => h) (fun _ _ _ _ h => h)
  have rest : Paid (code Mapped.basicCode) (smallHeadChanges fp rp m d) (Known (smallPreBasic D fp rp old pk))
      (smallAfterBasic D fp rp old pk) fee := by
    rw [basic_text_fixed]
    refine ⟨prov.budget p D,fun w fit u needs => ?_⟩
    obtain ⟨first,header⟩ := (known_append _ _ _).mp needs
    obtain ⟨heads,words⟩ := (known_append _ _ _).mp first
    obtain ⟨ctrl,regs⟩ := (known_append _ _ _).mp heads
    have seed := SlideAsk.ranked D p ((known_append _ _ _).mpr ⟨regs,words⟩)
    obtain ⟨v,j,st,_,pay,fr,borrow,out,ops,peak⟩ := prov.returns p D ad hp w fit u seed
    change Steps w Mapped.basicCode u v j at st
    change SameOutside (Mapped.basicArea p m d).cells u v at fr
    have lo := Mapped.basic_heap (p := p) (m := m) (d := d)
    have kept (i : ℕ) (ok : i∈RegisterBounds.holes) := protect seed st i ok
    have high (i : ℕ) (h : 257 < i) (e : i < p+2*m*d) := fr i (by simp [MVTrace.Area.cells]; omega)
    have carry : Known (callFrame D fp rp old pk) v := by
      apply transport (D := (Mapped.basicArea p m d).cells) _ fr header
      simp only [callFrame,askSaved,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
      repeat' apply And.intro
      all_goals first
        | (apply (park_scalar ..).mpr; simp [MVTrace.Area.cells]; dsimp [p,askWork] at *; omega)
        | (apply park_plane; intro i l r; simp [MVTrace.Area.cells]; dsimp [p,askWork] at *; omega)
    refine ⟨v,j,st,pay,fr.mono Finset.subset_union_right,(known_append ..).mpr ⟨?_,carry⟩,
      borrow,congrArg Run.out out⟩
    simp only [afterBasicArgs,physicalCallWords,List.cons_append,List.nil_append,known_cons,known_nil,and_true,
      reg,scalar_holds] at ctrl ⊢
    obtain ⟨a,b,c,e,g,n⟩ := ctrl
    refine ⟨(kept _ (by decide)).trans a,(kept _ (by decide)).trans b,(kept _ (by decide)).trans c,
      (kept _ (by decide)).trans e,(kept _ (by decide)).trans g,(kept _ (by decide)).trans n,ops,peak,?_⟩
    change SlideInstall.Data (SlideWire.word D) p v
    intro i
    exact (high _ (by omega) (by rw [Nat.mul_assoc]; omega)).trans (words.1 i)
  apply paid_relink _ (before.seq rest)
  intro pc
  simp only [smallQueryHead,Grid.Link.fragment_seq,Grid.Link.size_seq,List.append_assoc,Nat.add_assoc]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
