import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitTightWindowV8
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitWordFlowV8
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitCoeffSquareV8
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitAllocationProductV8
import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitInstallAddressesV8

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory VisitAccess VisitWords

theorem visitMarkKnown (xs : List Slice) {u : Memory} {X} (input : Known xs u)
    (wide : ∀ a∈xs, ∀ j : Fin a.len, bits (a.value j)≤X) (T : ℕ) :
    ∃ a G, Known xs a ∧ ShortBank.Unread G T a u ∧ ∀ i, bits (a i)≤X ∨ T<bits (a i) := by
  classical
  let used := fun i => ∃ x∈xs, ∃ j : Fin x.len, x.addr+j.val=i
  let G := u.support.filter (fun i => ¬used i)
  let huge : ℤ := ↑(2^T : ℕ)
  let a : Memory := Finsupp.indicator G (fun _ _ => huge)+u.filter (fun i => i∉G)
  have outside (i : ℕ) (h : i∉G) : a i=u i := by simp [a,h]
  have costly (i : ℕ) (h : i∈G) : T<bits (a i) := by
    have val : a i=huge := by simp [a,h]
    rw [val]; change T<(2^T:ℕ).size; rw [Nat.size_pow]; omega
  refine ⟨a,G,transport ?_ outside input,fun i => ?_,fun i => ?_⟩
  · intro x hx j inside
    exact (Finset.mem_filter.mp inside).2 ⟨x,hx,j,rfl⟩
  · by_cases hit : i∈G
    · exact Or.inr ⟨hit,costly i hit⟩
    · exact Or.inl (outside i hit).symm
  · by_cases hit : i∈G
    · exact Or.inr (costly i hit)
    · rw [outside i hit]
      by_cases usedI : used i
      · obtain ⟨x,hx,j,rfl⟩ := usedI
        exact Or.inl ((known_of_mem input hx j) ▸ wide x hx j)
      · have zero : u i=0 := by
          by_contra ne
          exact hit (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ne,usedI⟩)
        simp [zero,bits,FasterSVP.RAM.bits]

theorem visitInstallInputWidths {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let l := visitInstallLayout p B hp hj
    let a := visitInstallArgs B j
    let next := visitLayouts B (p+2*m*d) (j+1)
    2*zwidth a.coeff≤(w.env 0).width ∧
      ∀ x∈SlidePlacedInstall.inputs l a next.descriptor next.dataCursor next.childCount,
        ∀ i : Fin x.len, bits (x.value i)≤(w.env 0).width := by
  intro l a next
  have funds := fit.2
  change reserveWords m d (width B)+_+2≤_ at funds
  have fact := (Nat.le_mul_of_pos_left (4*visitInnerOperands a+4) (by omega : 0 < m+d+2)).trans
    ((Nat.le_add_right ..).trans (visitInnerReserveWords B ad hj))
  have basisW : width a.basis≤visitInnerOperands a := by dsimp only [visitInnerOperands,SlideInstall.measureArg]; omega
  have coeffW : zwidth a.coeff≤visitInnerOperands a := by dsimp only [visitInnerOperands,SlideInstall.measureArg]; omega
  have dims := visitTailRoom p B hp ad hj w fit
  have area := visitKernelRoom p B hp ad hj (Or.inr (rfl : l.fp=visitNode p B (j+1)))
    (Nat.le_add_right m d) ((Nat.sub_le d j).trans (Nat.le_add_left d m)) (Nat.zero_le _)
  have ceil : SlideInstall.ceiling l.work m (d-j)<w.hi := area.2.2.trans_le fit.1
  have start : l.base≤l.work := by dsimp only [SlidePlacedInstall.Layout.work,SlideInstall.bufferStart]; omega
  have endAt := numericalRoom l.work m (d-j)
  have up : LLL.limit l.work m (d-j)≤SlideInstall.ceiling l.work m (d-j) := le_max_left ..
  have order := visitDirectoryRoom p B (j+1)
  change next.descriptor≤l.fp ∧ next.dataCursor≤l.fp ∧ next.childCount≤l.fp at order
  have b := l.basisEnd
  have c := l.coeffEnd
  have e := l.outEnd
  have above : l.fp≤l.base := Nat.le_add_right ..
  refine ⟨by omega,?_⟩
  intro x hit i
  simp only [SlidePlacedInstall.inputs,SlidePlacedInstall.fields,SlidePlacedInstall.inputFields,SlideFrame.memoryFields,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact Top.bitsBelow (by omega)
    | exact C5.Widths.plane_of_width a.basis (by omega) i
    | exact (C5.Widths.coeff_word a.coeff i).trans (by omega)

section
local notation "installProgram" => VisitRanges.program
private theorem squareCounterSign : (VisitRanges.regMark (VisitRanges.chart 212).marks 73).1 .nonneg=true := by decide +kernel
attribute [local irreducible] VisitRanges.chart

theorem visitInstallWords {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j} (hj : j<d) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let l := visitInstallLayout p B hp hj
    let a := visitInstallArgs B j
    let next := visitLayouts B (p+2*m*d) (j+1)
    ∀ u, Known (SlidePlacedInstall.inputs l a next.descriptor next.dataCursor next.childCount) u →
      AtSteps installProgram (Executed.count SlideProgram.install u) (⟨0,u,false,0,0⟩ : State) (operandBound (w.env 0).width) := by
  intro l a next
  let w₀ := visitDataWindow p B
  let xs := SlidePlacedInstall.inputs l a next.descriptor next.dataCursor next.childCount
  have snug : InstallWindow.Safety w₀ SlideProgram.install (Known xs) := visitTightNative p B hp ad hj
  obtain ⟨b,model⟩ := SlidePlacedInstall.paid l a next.descriptor next.dataCursor next.childCount
  have room : (lowered SlideProgram.install).size≤w₀.hi := by
    have rows := ad.columns_le_rows
    have cells := reserve_local_cells m d (width B)
    have space := reserve_visit_work_room p B ad hp hj
    have bound : (lowered SlideProgram.install).size≤1024*4^4 := by decide +kernel
    have grow := Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left (show 4 ≤ m+d+2 by omega) 4)
    change _≤reserveTop p B
    omega
  obtain ⟨zc,word⟩ := visitInstallInputWidths p B hp ad hj w fit
  apply fromMarked (t := SlideProgram.install) VisitRanges.quiet (P := Known xs)
  · refine ⟨w₀,SlidePlacedInstall.fee l a,room,?_⟩
    intro u pre
    obtain ⟨z,k,st⟩ := snug u pre
    obtain ⟨z',n,path,pay,_,_⟩ := model b.window b.fits_window u pre
    exact ⟨z,k,st,(unique_steps st path).le.trans pay⟩
  · exact fun _ pre => visitMarkKnown xs pre word
  · intro n pre T initial cost
    have start := VisitRanges.entry_holds l a next.descriptor next.dataCursor next.childCount (by omega) pre
    obtain ⟨z,k,st⟩ := snug n pre
    let s : State := ⟨0,n,false,0,0⟩
    have special : Specials (w.env 0).width s := by
      refine ⟨fun _ _ h o fetch => installHighAt l.high start h fetch,?_,?_,?_⟩
      · intro i v h atStore
        rw [VisitRanges.allocationProduct l a _ _ _ (by omega) pre h atStore,←Nat.cast_mul]
        have fpWidth : bits (l.fp:ℤ)≤(w.env 0).width := word (reg 3 l.fp) (by
          simp [SlidePlacedInstall.inputs,SlidePlacedInstall.fields,l]) ⟨0,Nat.zero_lt_one⟩
        exact (Nat.size_le_size (by (have := l.outEnd; omega))).trans fpWidth
      · intro i v h site
        have inv := (VisitRanges.atState l.high start h).1
        rw [site] at inv
        exact (VisitRanges.regValid inv 73).1 .nonneg squareCounterSign
      · intro i v h site
        exact (VisitRanges.coefficientSquare l a _ _ _ (by omega) pre h site).trans zc
    have slack := visitDataWindow_slack p B hp w fit
    change (w₀.env 0).width+4≤(w.env 0).width at slack
    have trace := runWords (H := w₀.hi) (W := (w₀.env 0).width) initial (by omega) special
      (fun i v h live o fetch => (observed st room VisitRanges.quiet i v h live o fetch).1) cost
    exact fun i _ v h live o fetch => trace i v h live o fetch
end

/-- The original install fetch, its effective address, and its charged data word
all refer to the same memory on this invocation's native trace. -/
theorem visitInstallDynamicAccess {m d} (w : Window) (p : ℕ) (B : Mat m d) (hp : 257<p)
    (ad : SlideOracleV2.Admissible B) {j} (hj : j<d) (fit : (reserveStar.budget p B).fits w) :
    VisitInstallDynamicAccess w p B hp hj := by
  let l := visitInstallLayout p B hp hj
  let a := visitInstallArgs B j
  let next := visitLayouts B (p+2*m*d) (j+1)
  intro u pre n before z reached live o fetch
  have addr := visitInstallAddresses l a next.descriptor next.dataCursor next.childCount (by omega) pre
    n before z reached live o fetch
  have words := visitInstallWords p B hp ad hj w fit u pre n before z reached live o fetch
  cases o <;> try trivial
  case load dst ptr =>
    exact ⟨ConditionBank.high (by change 258≤z.mem ptr at addr; omega),words _ (by simp [operands])⟩
  case store ptr val =>
    exact ⟨ConditionBank.high (by have := addr.1; omega),addr.2,words _ (by simp [operands])⟩
  case jmpPos r target => exact words _ (by simp [operands])

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
