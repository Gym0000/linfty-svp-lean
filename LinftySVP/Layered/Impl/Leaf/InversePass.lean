import LinftySVP.Layered.Impl.Leaf.MatrixStore

/-! One inverse-cache entry from the preserved original basis and determinant.
The same integer buffers are reused while previously written entries remain. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.InversePass

open Algorithm Structured Model Kit ReduceBasis Prime.Prepare
open Prime.Prepare.Bird (magnitude outerRegs workSet passMax offset_lt)
open private copyRegs targetCells from LinftySVP.Layered.Impl.Prime.MatrixCopy


structure Workspace (w : Window) (n : ℕ) where
  source : ℕ
  spill : ℕ
  output : ℕ
  sourceLow : 257 < source
  sourceEnd : source+2*(n*n) ≤ spill
  outputLow : spill+6+3*(n*n) ≤ output
  outputEnd : output+2*(n*n) ≤ w.hi

variable {w : Window} {n : ℕ}

def Workspace.integer (x : Workspace w n) : Prime.Prepare.Bird.Layout w n :=
  InverseCopy.layout (p := x.spill) x.sourceLow (by have := x.sourceEnd; omega)
    (by have := x.outputLow; have := x.outputEnd; omega)

def Workspace.atIndex (x : Workspace w n) (i j : Fin n) :=
  x.output+2*(i.val*n+j.val)

structure Entry (x : Workspace w n) (A : RationalBasis n) (m : Memory) : Prop where
  dimension : m 27 = n
  source : m 110 = x.source
  spill : m 25 = x.spill
  den : m 66 = denominator A
  det : m 159 = (integers A).det
  output : m 167 = x.output
  two : m 4 = 2
  data : readWordsAt m x.source (pairs (entries A))

structure WordBudget (w : Window) (A : RationalBasis n) (U B : ℕ) : Prop where
  unit : 1 ≤ U
  source : ∀ q ∈ entries A, bits q.num ≤ (w.env 0).width ∧
    bits (q.den : ℤ) ≤ (w.env 0).width ∧ bits (scaled (denominator A) q) ≤ (w.env 0).width
  magnitude : ∀ i j, magnitude n (BirdDet.get n (InverseEntry.flat (Inverse.replaced A i j))) U
  envelope : bits (SignedDet.envelope n U : ℤ) ≤ (w.env 0).width
  den : bits (denominator A : ℤ) ≤ B
  original : bits (integers A).det ≤ B
  cofactor : ∀ i j, bits (Inverse.replaced A i j).det ≤ B
  limit : 2*B+1 ≤ (w.env 0).width

def code : Text := .seq InverseCopy.code (.seq InverseEntry.code MatrixStore.code)

def Workspace.changes (x : Workspace w n) (i j : Fin n) :=
  (Finset.range 258 ∪ cellRange (x.spill+6) (3*(n*n))) ∪ {x.atIndex i j,x.atIndex i j+1}

private theorem covered {x : Workspace w n} (i j : Fin n) :
    InverseCopy.writes x.spill n ∪ InverseEntry.writes x.integer j ∪ MatrixStore.writes (x.atIndex i j) ⊆
      x.changes i j := by
  have atRow : j.val*n+n ≤ n*n := by
    have h := Nat.mul_le_mul_right n j.isLt
    change (j.val+1)*n ≤ _ at h
    simpa only [Nat.add_mul,Nat.one_mul] using h
  intro r hr
  have bank (h : r ∈ Finset.range 258) : r ∈ x.changes i j :=
    Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have slab (lo : x.spill+6 ≤ r) (hi : r < x.spill+6+3*(n*n)) : r ∈ x.changes i j :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨lo,hi⟩))
  rcases Finset.mem_union.mp hr with h|h
  · rcases Finset.mem_union.mp h with cp|entry
    · simp only [InverseCopy.writes,targetCells,cellRange,Finset.mem_union,Finset.mem_Ico] at cp
      rcases cp with cp|cp|cp|cp
      · exact bank ((by decide : InverseCopy.bankWrites ⊆ Finset.range 258) cp)
      · exact bank ((by decide : copyRegs ⊆ Finset.range 258) cp)
      · exact slab (by omega) (by omega)
      · exact slab (by omega) (by omega)
    · simp only [InverseEntry.writes,SignedDet.writes,workSet,ReplaceRow.writes,ReplaceRow.rows,
        Workspace.integer,InverseCopy.layout,cellRange,Finset.mem_union,Finset.mem_Ico] at entry
      rcases entry with (((rB|rA|rF)|((sB|sF|sG)|sR))|pR)|last
      · exact bank ((by decide : ReplaceRow.scratch ⊆ Finset.range 258) rB)
      · exact slab (by omega) (by omega)
      · exact slab (by omega) (by omega)
      · exact bank ((by decide : outerRegs ⊆ Finset.range 258) sB)
      · exact slab (by omega) (by omega)
      · exact slab (by omega) (by omega)
      · exact bank ((by decide : ({63,64} : Finset ℕ) ⊆ Finset.range 258) sR)
      · exact bank ((by decide : ({75,76,77} : Finset ℕ) ⊆ Finset.range 258) pR)
      · exact bank ((by decide : Inverse.writes ⊆ Finset.range 258) last)
  · simp only [MatrixStore.writes,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h|h|h
    · apply bank
      simp [h]
    · apply bank
      simp [h]
    · exact Finset.mem_union_right _ (by simp [h])
    · exact Finset.mem_union_right _ (by simp [h])

theorem path_with_bank (x : Workspace w n) {A : RationalBasis n} {m : Memory} {B U : ℕ}
    (inData : Entry x A m) (word : WordBudget w A U B) (i j : Fin n)
    (atI : m 169 = i.val) (atJ : m 168 = j.val) (bank : Finset ℕ)
    (safe : ∀ r ∈ bank, r < 258 ∧ r ∉ InverseCopy.bankWrites ∪ copyRegs ∧
      r ∉ ReplaceRow.scratch ∪ outerRegs ∪ {63,64,75,76,77} ∪ Inverse.writes ∧ r ≠ 172 ∧ r ≠ 173) :
    ∃ u k, Steps w code m u k ∧
      k ≤ 88+14*(n*n)+8*n+(n-1)*(passMax n+3)+30*(2*B+1) ∧
      SameOutside (x.changes i j) m u ∧ Entry x A u ∧
      Rational.Pair u (x.atIndex i j) (rationalInverse A i j) ∧ u 170 = m 170 ∧ u 171 = m 171 ∧
      (∀ r ∈ bank, u r = m r) := by
  have before := x.sourceEnd
  have above := x.sourceLow
  have after := x.outputLow
  have endIn := x.outputEnd
  have pos : 257 < x.spill+6 := by omega
  have near : 257 < x.output := by omega
  have cap : x.spill+6+3*(n*n) ≤ w.hi := by omega
  obtain ⟨v,fill,vf,data⟩ := InverseCopy.path inData.dimension inData.source inData.spill inData.den inData.data
    above (by omega) cap (word.den.trans (by have := word.limit; omega)) word.source
  have vKeep (i : ℕ) (small : i < 258) (safe : i ∉ InverseCopy.bankWrites ∪ copyRegs) :
      v i = m i := by
    apply vf
    rw [Finset.mem_union,not_or] at safe
    intro h
    simp only [InverseCopy.writes,targetCells,cellRange,Finset.mem_union,Finset.mem_Ico] at h
    rcases h with h|h|h|h
    · exact safe.1 h
    · exact safe.2 h
    · omega
    · omega
  obtain ⟨s,k,compute,bound,sf,pair,pairWord⟩ := InverseEntry.path x.integer A i j v data
    (by rfl) ((vKeep 168 (by decide) (by decide)).trans atJ)
    ((vKeep 169 (by decide) (by decide)).trans atI)
    ((vKeep 4 (by decide) (by decide)).trans inData.two)
    ((vKeep 66 (by decide) (by decide)).trans inData.den)
    ((vKeep 159 (by decide) (by decide)).trans inData.det)
    word.unit (word.magnitude i j) word.envelope word.den (word.cofactor i j) word.original word.limit
  let localBank := ReplaceRow.scratch ∪ outerRegs ∪ {63,64,75,76,77} ∪ Inverse.writes
  have sKeep (r : ℕ) (lo : r < 258) (safe : r ∉ localBank) : s r = v r := by
    apply sf
    intro v
    have low : 257 < x.spill+6 := pos
    simp only [localBank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,not_or] at safe
    simp only [InverseEntry.writes,SignedDet.writes,workSet,ReplaceRow.writes,ReplaceRow.rows,
      Workspace.integer,InverseCopy.layout,cellRange,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,Finset.mem_Ico] at v
    rcases v with (((p|p|p)|((p|p|p)|p|p))|p|p|p)|p <;> first | omega | tauto
  obtain ⟨u,store,uf,out⟩ := MatrixStore.path i j
    ((sKeep 27 (by decide) (by decide)).trans ((vKeep 27 (by decide) (by decide)).trans inData.dimension))
    ((sKeep 167 (by decide) (by decide)).trans ((vKeep 167 (by decide) (by decide)).trans inData.output))
    ((sKeep 169 (by decide) (by decide)).trans ((vKeep 169 (by decide) (by decide)).trans atI))
    ((sKeep 168 (by decide) (by decide)).trans ((vKeep 168 (by decide) (by decide)).trans atJ))
    ((sKeep 3 (by decide) (by decide)).trans data.one) pair pairWord near endIn word.limit
  have frame : SameOutside (x.changes i j) m u := ((vf.union_trans sf).union_trans uf).mono (covered i j)
  have preserve (r : ℕ) (small : r < 258) (a1 : r ∉ InverseCopy.bankWrites ∪ copyRegs)
      (a2 : r ∉ localBank) (a3 : r ≠ 172 ∧ r ≠ 173) : u r = m r := by
    have last : r ∉ MatrixStore.writes (x.atIndex i j) := by
      have low := x.outputLow
      simp [MatrixStore.writes,Workspace.atIndex,a3.1,a3.2]
      omega
    exact ((uf r last).trans (sKeep r small a2)).trans (vKeep r small a1)
  have original : readWordsAt u x.source (pairs (entries A)) := by
    intro k hk
    have len : (pairs (entries A)).length = 2*(n*n) := by simp [pairs_length,entries_length]
    have lo : 257 < x.source+k := by omega
    have hi : x.source+k < x.spill+6 := by omega
    have safe : x.source+k ∉ x.changes i j := by
      intro e
      change x.source+k ∈ (Finset.range 258 ∪ cellRange (x.spill+6) (3*(n*n))) ∪
        ({x.atIndex i j,x.atIndex i j+1} : Finset ℕ) at e
      rcases Finset.mem_union.mp e with e|e
      · rcases Finset.mem_union.mp e with e|e
        · have := Finset.mem_range.mp e; omega
        · exact (by have := (Finset.mem_Ico.mp e).1; omega : False)
      · simp only [Finset.mem_insert,Finset.mem_singleton,Workspace.atIndex] at e
        omega
    exact (frame _ safe).trans (inData.data k hk)
  refine ⟨u,15+14*(n*n)+(k+7),fill.seq (compute.seq store),by omega,frame,?_,out,
    preserve 170 (by decide) (by decide) (by decide) (by decide),
    preserve 171 (by decide) (by decide) (by decide) (by decide),?_⟩
  swap
  · intro r hr
    obtain ⟨small,copy,compute,store⟩ := safe r hr
    exact preserve r small copy compute store
  exact ⟨(preserve 27 (by decide) (by decide) (by decide) (by decide)).trans inData.dimension,
    (preserve 110 (by decide) (by decide) (by decide) (by decide)).trans inData.source,
    (preserve 25 (by decide) (by decide) (by decide) (by decide)).trans inData.spill,
    (preserve 66 (by decide) (by decide) (by decide) (by decide)).trans inData.den,
    (preserve 159 (by decide) (by decide) (by decide) (by decide)).trans inData.det,
    (preserve 167 (by decide) (by decide) (by decide) (by decide)).trans inData.output,
    (preserve 4 (by decide) (by decide) (by decide) (by decide)).trans inData.two,original⟩

theorem path (x : Workspace w n) {A : RationalBasis n} {m : Memory} {B U : ℕ}
    (inData : Entry x A m) (word : WordBudget w A U B) (i j : Fin n)
    (atI : m 169 = i.val) (atJ : m 168 = j.val) :
    ∃ u k, Steps w code m u k ∧
      k ≤ 88+14*(n*n)+8*n+(n-1)*(passMax n+3)+30*(2*B+1) ∧
      SameOutside (x.changes i j) m u ∧ Entry x A u ∧
      Rational.Pair u (x.atIndex i j) (rationalInverse A i j) ∧ u 170 = m 170 ∧ u 171 = m 171 := by
  obtain ⟨u,k,run,cost,frame,entry,out,kEq,rEq,_⟩ :=
    path_with_bank x inData word i j atI atJ ∅ (by simp)
  exact ⟨u,k,run,cost,frame,entry,out,kEq,rEq⟩

end LinftySVP.Layered.Main.Impl.Leaf.InversePass
