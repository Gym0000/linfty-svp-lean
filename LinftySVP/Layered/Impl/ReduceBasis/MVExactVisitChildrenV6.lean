import LinftySVP.Layered.Impl.ReduceBasis.MVExactBranchHistoryV6
import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveChildren
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunBasic
import LinftySVP.Layered.Impl.ReduceBasis.Kern2Support

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code virtual)
open ArrayAudit (facts)
open private before_small from LinftySVP.Layered.Impl.ReduceBasis.MVExactSmallHeadV5

def ExecutesIn (w : Window) (t : Text) (P : Memory → Prop) :=
  ∀ u, P u → ∃ v k, Steps w t u v k

def smallPrepareText : Text := .seq (code (seqs smallSetupParts)) (code (seqs (SlideAsk.prepareTexts 0 55 20)))

def smallArmFee {m r} (D : Mat m r) :=
  (55+askSetupCost m r+((query (@basicMV) D).work+SlideOracleV2.extra D))+
    (SlideQuery.overhead D (basicMV D).out+(87+(6+0)))

def largeArmFee {m r} (D : Mat m r) := longOpeningFee D+((shortVia (@basicMV) D (half r)).work+66)

/-- The two tight-window runs adjacent to the prepared call, together with
the caller-side setup, commit, and the seven saved controls. -/
structure SmallVisitShell {m r} (w : Window) (D : Mat m r) (fp cur src old pk : ℕ) : Prop where
  prepare : ExecutesIn w smallPrepareText (Known (smallVisitArgs D fp cur src old pk))
  basic : BasicShell w (askWork cur m r) D
  controls : let t := askWork cur m r
    KeepsControls Pick.prepared (PreparedInput D (lll D) (Mapped.frame t m r)
      (LLL.uBase (BasicPreparation.scratch t m r) m r) 0 0)
  commit : ExecutesIn w smallQueryRest (smallAfterBasic D fp cur old pk)

theorem small_basic_in_reserve (R : UniformPreparedResources) (law : ReservePreparedWordLaw R)
    (ep : UniformPreparedSpec.Endpoint R) {m d} (p : ℕ) (B : Mat m d)
    (hp : 257<p) (ad : SlideOracleV2.Admissible B) {j : ℕ} (hj : j<d)
    (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let D := visitDual B j
    let q := askWork (visitWork p B j) m (d-j)
    BasicShell w q D → BasicIn w q D := by
  intro D q shell u hu
  let fp := Mapped.frame q m (d-j)
  let up := LLL.uBase (BasicPreparation.scratch q m (d-j)) m (d-j)
  have high : 257<q := by
    have h := visit_work_high p B hp hj.le
    dsimp only [q,askWork]; omega
  have room := Mapped.basicRoom q m (d-j) high
  have prepared := ep D (lll D) fp up 0 0 room.uHigh room.changeEnd
  have cap := (reserve_small_prepared ep p B ad hp hj ((reserve_prepared_words law B ad).2 j hj)).2
  obtain ⟨x,k,first⟩ := shell.front u hu
  obtain ⟨a,ref⟩ := Mapped.basic_front_paid D q high
  obtain ⟨x',_,other,_,_,enter⟩ := ref a.window a.fits_window u hu
  obtain rfl : x=x' := uniqueMemory first other
  obtain ⟨y,i,core,_,_,borrow⟩ := prepared.run w (cap.fits fit) x enter
  obtain ⟨z,s,back⟩ := shell.finish y borrow
  exact ⟨z,k+(i+s),Grid.Link.steps SlideOracleV2.basic_regroup (first.seq (core.seq back))⟩

theorem small_arm_in_reserve (R : UniformPreparedResources) (law : ReservePreparedWordLaw R)
    (ep : UniformPreparedSpec.Endpoint R) {m d} (p : ℕ) (B : Mat m d)
    (hp : 257<p) (ad : SlideOracleV2.Admissible B) {j : ℕ} (hj : j<d)
    (w : Window) (fit : (reserveStar.budget p B).fits w) (basic : SlideOracleV2.BasicResources)
    (src old pk : ℕ) :
    let fp := p+2*m*d
    let D := visitDual B j
    let cur := visitWork p B j
    Buffer fp cur src (2*(m*(d-j))) → SmallVisitShell w D fp cur src old pk →
    Top.PFrag w (code (ConditionProgram.shortCall Mapped.basicCode)) (smallBranchArea fp cur m (d-j))
      (Known (smallVisitArgs D fp cur src old pk)) (smallVisitResult D fp cur old pk) (smallArmFee D) := by
  intro fp D cur buf shell
  have node := (visitLayouts_ok B fp j hj.le).cursor
  change fp+96+2*(d*d) ≤ visitNode p B j at node
  have fresh := visit_work_fresh p B j
  change visitNode p B j+3 ≤ cur at fresh
  have high : 257<fp := by dsimp [fp]; omega
  let q := askWork cur m (d-j)
  have qHigh : 257<q := by dsimp [q,askWork]; omega
  have protect : KeepsControls Mapped.basicCode (Represents (facts (Rank.seed q D))) := basic_controls_of_prepared ep D q qHigh shell.controls
  have adD := visit_admissible B ad hj
  have head : Top.PFrag w (smallQueryHead Mapped.basicCode) (smallHeadChanges fp cur m (d-j))
      (Known (smallVisitArgs D fp cur src old pk)) (smallAfterBasic D fp cur old pk)
      ((55+askSetupCost m (d-j))+((query (@basicMV) D).work+SlideOracleV2.extra D)) := by
    apply Kern2.paidP (small_head_kept D fp cur src old pk high (by omega) buf adD basic protect)
    intro u h
    obtain ⟨x,k,setup,_,_,needs⟩ := Kern2.paidP (before_small D fp cur src old pk high (by omega) buf) shell.prepare u h
    obtain ⟨first,_⟩ := (known_append _ _ _).mp needs
    obtain ⟨headers,mat⟩ := (known_append _ _ _).mp first
    obtain ⟨_,regs⟩ := (known_append _ _ _).mp headers
    obtain ⟨y,i,call⟩ := (small_basic_in_reserve R law ep p B hp ad hj w fit shell.basic) x (SlideAsk.ranked D q ((known_append ..).mpr ⟨regs,mat⟩))
    rw [← basic_text_fixed] at call
    exact ⟨y,k+i,Grid.Link.steps (t := smallQueryHead Mapped.basicCode) (by
      intro pc
      simp only [smallQueryHead,Grid.Link.fragment_seq,Grid.Link.size_seq,List.append_assoc,Nat.add_assoc])
      (setup.seq call)⟩
  apply Kern2.paidP (small_visit_paid D fp cur src old pk high (by omega) buf adD basic protect)
  intro u h
  obtain ⟨x,k,first,_,_,mid⟩ := head u h
  obtain ⟨y,i,last⟩ := shell.commit x mid
  exact ⟨y,k+i,Grid.Link.steps (small_query_split Mapped.basicCode) (first.seq last)⟩

def largeReturnInput {m r} (D : Mat m r) (fp cur old pk : ℕ) (saved : Fin 7 → ℤ) (u : Memory) :=
  let child := cur+7
  shortSaved D child u ∧ ParkedControls cur saved u ∧ Known (parentReturnFields fp old pk
    (SlidePort.descBase child m r) (SlidePort.scratchBase child (Mapped.shortArgs D) .shortVia)) u

structure LargeVisitShell {m r} (w : Window) (D : Mat m r) (fp cur src old pk : ℕ) (saved : Fin 7 → ℤ) : Prop where
  prepare : ExecutesIn w (.seq (code ConditionProgram.canonicalLayout) (code ConditionProgram.prepareChild))
    (Known (longArgs D fp cur src old pk saved))
  receive : ExecutesIn w (code ConditionProgram.receiveChild) (largeReturnInput D fp cur old pk saved)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
