import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitStateV6

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)

def visitSaved (fp : ℕ) (i : Fin 7) : ℤ := if i=0 then fp else 0

def visitOldOps {m d} (B : Mat m d) (j : ℕ) :=
  let s := conditionPrefix B j
  s.localOps+arithmeticFee (firstWidth B s.out (d-j))
def visitOldPeak {m d} (B : Mat m d) (j : ℕ) :=
  let s := conditionPrefix B j
  max s.peak (firstWidth B s.out (d-j))
def visitPlanesAt {m d} (p : ℕ) (B : Mat m d) (j : ℕ) := iterationPlanes (visitNode p B j) m d (d-j)
def visitRecord {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  visitChunk (visitDual B j) (visitNode p B j) (visitWork p B j)

def visitArmInput {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let fp := p+2*m*d
  let D := visitDual B j
  let cur := visitWork p B j
  let src := (visitPlanesAt p B j).dual
  let old := visitOldOps B j
  let pk := visitOldPeak B j
  if d-j<4 then smallVisitArgs D fp cur src old pk else longArgs D fp cur src old pk (visitSaved fp)

def visitArmReturn {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let fp := p+2*m*d
  let D := visitDual B j
  let cur := visitWork p B j
  let old := visitOldOps B j
  let pk := visitOldPeak B j
  if d-j<4 then smallVisitResult D fp cur old pk else longResult D fp cur old pk (visitSaved fp)

def visitArmArea {m d} (p : ℕ) (B : Mat m d) (j : ℕ) :=
  let fp := p+2*m*d
  let cur := visitWork p B j
  if d-j<4 then smallBranchArea fp cur m (d-j) else longBranchArea (visitDual B j) fp cur

def visitArmFee {m d} (B : Mat m d) (j : ℕ) :=
  if d-j<4 then 3+smallArmFee (visitDual B j) else 1+largeArmFee (visitDual B j)

structure VisitGate {m d} (p : ℕ) (B : Mat m d) (j : ℕ) (u : Memory) : Prop where
  test : u 150=((d-j:ℕ):ℤ)-3
  args : Known (visitArmInput p B j) u
  pending : pendingChunk (p+2*m*d) (visitNode p B j) (visitLayouts B (p+2*m*d) j).chunks u

def VisitBranchShell {m d} (p : ℕ) (B : Mat m d) (j : ℕ) (w : Window) :=
  let fp := p+2*m*d
  let D := visitDual B j
  let cur := visitWork p B j
  let src := (visitPlanesAt p B j).dual
  let old := visitOldOps B j
  let pk := visitOldPeak B j
  if d-j<4 then SmallVisitShell w D fp cur src old pk else LargeVisitShell w D fp cur src old pk (visitSaved fp)

/-- Keep the actual return memory, including the borrowed answer, and the
narrow branch footprint. The false arm writes ctl on the jump back. -/
def visitArmExit {m d} (p : ℕ) (B : Mat m d) (j : ℕ) (v : Memory) :=
  ∃ u z, VisitGate p B j u ∧ visitArmReturn p B j z ∧ SameOutside (visitArmArea p B j) u z ∧
    SameOutside {ctl} z v

theorem visit_arm_report {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) {j : ℕ} (hj : j<d)
    {v : Memory} (out : visitArmExit p B j v) :
    let fp := p+2*m*d
    let c := visitRecord p B j
    let cs := (visitLayouts B fp j).chunks
    branchReport fp c v ∧ pendingChunk fp c.node cs v := by
  intro fp c cs
  let node := visitNode p B j
  let cur := visitWork p B j
  let floor := firstScratch fp d
  have high : 257<fp := by dsimp [fp]; omega
  have above : fp+96≤floor := Nat.le_add_right ..
  have nodeLow : floor≤node := (visitLayouts_ok B fp j hj.le).cursor
  have free : node+3≤cur := visit_work_fresh p B j
  have ok := visitLayouts_ok B fp j hj.le
  obtain ⟨u,z,gate,output,fr,reset⟩ := out
  have report : branchReport fp c z := by
    by_cases h : d-j<4
    · simp only [visitArmReturn,h,ite_true] at output
      exact small_report _ fp node cur _ _ h (by omega) free output
    · simp only [visitArmReturn,h,ite_false] at output
      exact long_report _ fp node cur _ _ _ (by simp [visitSaved,fp]) (by omega) free output
  have preserved (i : ℕ) (atOld : i=fp+59 ∨ i=fp+58 ∨ (floor ≤ i ∧ i ≤ node)) : v i=u i := by
    have after : v i=z i := reset i (by simp [show ctl=256 from rfl]; omega)
    apply after.trans (fr i ?_)
    by_cases h : d-j<4
    · simp only [visitArmArea,h,ite_true]
      exact small_history_frame fp floor node cur m (d-j) high above nodeLow free i atOld
    · simp only [visitArmArea,h,ite_false]
      exact long_history_frame _ fp floor node cur high above nodeLow free i atOld
  obtain ⟨fields,record⟩ := report
  have atNode : c.node=node := rfl
  refine ⟨⟨transport ?_ reset fields,DurableDir.keep record ?_⟩,?_,?_,?_,?_⟩
  · simp only [safe_cons,safe_nil,and_true,reg,field,park_scalar]
    simp [show ctl=256 from rfl]; omega
  · intro i lo _
    exact reset i (by simp [show ctl=256 from rfl]; omega)
  · exact (preserved _ (Or.inl rfl)).trans gate.pending.1
  · exact (preserved _ (Or.inr (Or.inl rfl))).trans gate.pending.2.1
  · exact (preserved _ (Or.inr (Or.inr ⟨nodeLow,le_rfl⟩))).trans gate.pending.2.2.1
  · apply ClosedChunk.keep ok.ordered gate.pending.2.2.2
    intro i lo hi
    exact preserved i (Or.inr (Or.inr ⟨lo,(hi.le.trans ok.frontier)⟩))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
