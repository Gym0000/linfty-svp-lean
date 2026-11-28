import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourceEntry
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourceArena
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourceProtected

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory SlideShort
open private ShortBank.writes ShortBank.written ShortBank.instructionWrites ShortBank.calledStatic ShortBank.suffixStatic
  from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelAccess

def addressedIn (area : Finset ℕ) (u : Memory) : Instr → Prop
  | .load _ p | .store p _ => (u p).toNat∈area
  | _ => True

private theorem inside_of_paid {t : Text} {P Q : Memory → Prop} {A W : Finset ℕ} {fee : ℕ}
    (spec : Paid t A P Q fee) (det : (fragment ctl (lowered t) 0).all quiet=true)
    (sub : A⊆W) (free : ∀ u, P u → ∀ i∉W, ∀ z, P (u.update i z))
    (u : Memory) (pre : P u) : AtSteps (fragment ctl (lowered t) 0) (Executed.count t u)
      (⟨0,u,false,0,0⟩ : State) (addressedIn W) := by
  intro j hj x hx live i fetch
  cases i with
  | load d p | store p d =>
    by_contra miss
    have guard := pointerOutside_of_paid spec det pre (x.mem p).toNat (fun a => miss (sub a))
      (free u pre _ miss) j hj x hx live _ fetch
    exact guard rfl
  | _ => trivial

private theorem quietOfWrites (t : Text) (ok : ShortBank.writes t=true) :
    (fragment ctl (lowered t) 0).all quiet=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have h := List.all_eq_true.mp (ShortBank.written t 0 ok) i hi
  cases i <;> first | rfl | contradiction

private theorem calledQuiet (s : SlideOracleV2.BasicResources) :
    (fragment ctl (lowered (SlideSelectedV2.called (SlideOracleV2.basicProvider s))) 0).all quiet=true :=
  quietOfWrites _ (ShortBank.calledStatic s)

private theorem suffixQuiet : (fragment ctl (lowered (basicSuffix Mapped.basicCode)) 0).all quiet=true :=
  quietOfWrites _ ShortBank.suffixStatic

private theorem includeFrame {a b child} (h : a≤b) : parentArea child a ⊆ parentArea child b :=
  Finset.union_subset_union_right (Finset.Ico_subset_Ico le_rfl h)

private theorem includeEntry {a child} : entryCells child a ⊆ parentArea child a :=
  Finset.union_subset_union_left (Finset.Ico_subset_Ico le_rfl (by decide))

theorem calledPointers (s : SlideOracleV2.BasicResources) {m d} (D : Mat m d) (large : 4≤d)
    (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257<child) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    let t := SlideSelectedV2.called (SlideOracleV2.basicProvider s)
    ∀ u, Known (openingOut l D) u → AtSteps (fragment ctl (lowered t) 0) (Executed.count t u)
      (⟨0,u,false,0,0⟩ : State) (addressedIn (parentArea child (shortBudget child D).top)) := by
  intro l t
  obtain ⟨lo,hi,_⟩ := SlideOracleV2.half_range large
  let provider := SlideOracleV2.basicProvider s
  have call := SlideSelectedV2.innerCall (@basicMV) provider D l (SlideVisitV2.innerTop provider l)
    (SlideVisitV2.innerCharge (@basicMV) D l) (SlideVisitV2.inner (@basicMV) provider D l ad lo hi (basic_exact _))
  have cap : max (SlideVisitV2.innerTop provider l) (l.work+96) ≤ _ := calledAreaTop D large ad s child high
  apply inside_of_paid call (calledQuiet s) (includeFrame cap)
  intro u h key miss z
  exact updateOpening l D h ((le_max_right ..).trans cap) (fun e => miss (includeEntry e)) z

theorem suffixPointers (s : SlideOracleV2.BasicResources) {m d} (D : Mat m d) (large : 4≤d)
    (ad : SlideOracleV2.Admissible D) (child : ℕ) (high : 257<child) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    let r := slide (@basicMV) D (half d)
    let t := basicSuffix Mapped.basicCode
    ∀ u, WithHistory l (live l low D r) r.calls u → AtSteps (fragment ctl (lowered t) 0) (Executed.count t u)
      (⟨0,u,false,0,0⟩ : State) (addressedIn (parentArea child (shortBudget child D).top)) := by
  intro l r t
  obtain ⟨lo,hi,_⟩ := SlideOracleV2.half_range large
  have tail := SlideSelectedV2.suffixV2 (@basicMV) (SlideOracleV2.basicProvider s) D l low ad lo hi (basic_exact _)
  have room : l.work+672+_+_ ≤ (shortBudget child D).top := short_layout_room D child high ad
  apply inside_of_paid tail suffixQuiet (includeFrame (suffixAreaTop D large ad s child high))
  intro u h key miss z
  exact updateHistory l D r h (by omega) (fun e => miss (includeEntry e)) z

/-- On the raw source bank, the displaced indices 3 through 9 are the
only indices in the semantic frame outside the renamed writable bank. -/
theorem owned_of_fixed {a child top : ℕ} (owned : a∈parentArea child top)
    (fixed : ConditionBank.number a=a) : a∈Face.bankArea ∪ Finset.Ico child top := by
  rcases Finset.mem_union.mp owned with reg|heap
  · obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp reg
    have min : 10≤a := by
      by_contra! small
      have moved : ∀ i : Fin 10, 3 ≤ i.val → ConditionBank.number i.val≠i.val := by decide
      exact moved ⟨a,small⟩ lo fixed
    exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨min,hi⟩)
  · exact Finset.mem_union_right _ heap

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
