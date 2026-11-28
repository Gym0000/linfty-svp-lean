import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelCalled

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel ConditionBank C5 SlideSteps SlideMemory SlideShort

private def inBank (d : ℕ) := decide (10 ≤ number d ∧ number d < 257)

private def opWrites : I → Bool
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _ | .emod d _ _ | .load d _ => inBank d.val
  | .store _ _ => true
  | .fairBit _ => false

private def writes : Text → Bool
  | .skip => true
  | .atom o => opWrites o
  | .seq a b | .ifPos _ a b => writes a && writes b
  | .whilePos _ a => writes a

private def instructionWrites : Instr → Bool
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _ | .emod d _ _ | .load d _ => inBank d
  | .store _ _ | .jmpPos _ _ => true
  | .randBit _ | .halt => false

private theorem written (t : Text) (p : ℕ) (ok : writes t=true) :
    (fragment ctl (lowered t) p).all instructionWrites=true := by
  induction t generalizing p with
  | skip => rfl
  | atom o => cases o <;> first | rfl | contradiction | simpa [lowered,Named.Stmt.lower,Named.Op.lower,bank,fragment,locations,Event.instruction,
      Op.instruction,instructionWrites,writes,opWrites] using ok
  | seq a b ia ib =>
    obtain ⟨wa,wb⟩ := Bool.and_eq_true_iff.mp ok
    simp only [lowered,Named.Stmt.lower,fragment_seq,List.all_append,Bool.and_eq_true]
    exact ⟨ia _ wa,ib _ wb⟩
  | ifPos n a b ia ib =>
    obtain ⟨wa,wb⟩ := Bool.and_eq_true_iff.mp ok
    simp only [lowered,Named.Stmt.lower,fragment_ifPos,List.all_append,List.all_cons,List.all_nil,
      instructionWrites,show inBank ctl=true from rfl,Bool.true_and,Bool.and_true,Bool.and_eq_true]
    exact ⟨ib _ wb,ia _ wa⟩
  | whilePos n a ih =>
    simp only [lowered,Named.Stmt.lower,fragment_whilePos,List.all_append,List.all_cons,List.all_nil,
      instructionWrites,show inBank ctl=true from rfl,Bool.true_and,Bool.and_true]
    exact ih _ ok

/-- The remaining original-program tests have only three opcode cases. -/
def accessData (E : Finset ℕ) (X : ℕ) (u : Memory) : Instr → Prop
  | .load _ a => number (u a).toNat=(u a).toNat ∧ bits (u (u a).toNat) ≤ X
  | .store a b => number (u a).toNat=(u a).toNat ∧ (u a).toNat∈E ∧ bits (u b) ≤ X
  | .jmpPos a _ => bits (u a) ≤ X
  | _ => True

def sourceAccess (E : Finset ℕ) (X : ℕ) (t : Text) (P : Memory → Prop) : Prop :=
  ∀ u, P u → AtSteps (fragment ctl (lowered t) 0) (Executed.count t u) (⟨0,u,false,0,0⟩ : State) (accessData E X)

private theorem checkedOfData {E X w t P} (bank : Face.bankArea ⊆ E) (ok : writes t=true)
    (width : X ≤ (w.env 0).width) (check : sourceAccess E X t P) : Accesses w E t P := by
  intro u h j lt a ha live i fetch
  have dyn := check u h j lt a ha live i fetch
  have fixed := List.all_eq_true.mp (written t 0 ok) i (List.mem_of_getElem? fetch)
  have direct {r} (yes : inBank r=true) : number r∈E := bank (Finset.mem_Ico.mpr (of_decide_eq_true yes))
  cases i <;> simp only [accessData,extraAccess,instructionWrites] at *
  all_goals first | exact direct fixed | contradiction | exact dyn.trans width |
    exact ⟨dyn.1,direct fixed,dyn.2.trans width⟩ | exact ⟨dyn.1,dyn.2.1,dyn.2.2.trans width⟩

private theorem calledStatic (basic : SlideOracleV2.BasicResources) :
    writes (SlideSelectedV2.called (SlideOracleV2.basicProvider basic))=true := by
  change writes (SlideCalls.invoke (SlideSelectedV2.slideText Mapped.basicCode) [(0,0),(1,1),(2,2),(5,5),(10,18)])=true
  decide +kernel

private theorem suffixStatic : writes (basicSuffix Mapped.basicCode)=true := by decide +kernel

/-- The two checks have no machine-window parameter. Each runs at PC zero
and uses the width of the given reservation, including its address bits. -/
theorem shortFuelPhases_of_sourceAccess {R} (rb : UniformPreparedSpec.Endpoint R) (law : ReservePreparedWordLaw R)
    {m d} (D : Mat m d) (large : 4 ≤ d) (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257<child) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    let r := slide (@basicMV) D (half d)
    let E := Face.bankArea ∪ Finset.Ico child (shortBudget child D).top
    let X := (shortBudget₂ child D).width
    let t := SlideSelectedV2.called (SlideOracleV2.basicProvider (basic_of_endpoint rb))
    sourceAccess E X t (Known (openingOut l D)) →
    sourceAccess E X (basicSuffix Mapped.basicCode) (WithHistory l (live l low D r) r.calls) →
    ShortFuelPhases (basic_of_endpoint rb) D child high := by
  intro l r E X t ca su
  apply shortFuelPhases_of_accesses rb law D large ad child high
  · intro w fit
    exact checkedOfData Finset.subset_union_left (calledStatic _) fit.2 ca
  · intro w fit
    exact checkedOfData Finset.subset_union_left suffixStatic fit.2 su

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
