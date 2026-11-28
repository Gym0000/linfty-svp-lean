import LinftySVP.Layered.Impl.ReduceBasis.MVExactBasicControlsV5

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShellFlow
open Algorithm Structured Kit ArrayKernel RegisterBounds

/-- Register lower bounds, with an exact zero for jump pruning and moves. -/
structure Info where
  core : Facts := {}
  zero : ℕ := 0
  deriving BEq, Inhabited, Lean.ToExpr

def Info.Holds (s : Info) (u : Memory) :=
  s.core.Holds u ∧ ∀ r, r≤256 → s.zero.testBit r=true → u r=0

def Info.meet (a b : Info) : Info := ⟨a.core.meet b.core,a.zero &&& b.zero⟩
def Info.supplies (a b : Info) := a.core.supplies b.core && (a.zero &&& b.zero == b.zero)

theorem Info.weaken {a b : Info} {u : Memory} (h : a.Holds u) (enough : a.supplies b=true) : b.Holds u := by
  obtain ⟨base,zeros⟩ := Bool.and_eq_true_iff.mp enough
  refine ⟨Facts.weaken h.1 base,?_⟩
  intro r low hit
  exact h.2 r low (by simpa [Nat.testBit_and,hit] using (congrArg (fun (n : ℕ) => n.testBit r) (beq_iff_eq.mp zeros)))

def Info.put (s : Info) (r : ℕ) (v : Value) (z : Bool) : Info :=
  ⟨s.core.set r v,changeBit s.zero r z⟩

theorem Info.write {s : Info} {u : Memory} (h : s.Holds u) (r : ℕ) {v x z} (value : Valid v x) (zero : z=true → x=0) :
    (s.put r v z).Holds (u.update r x) := by
  refine ⟨Facts.write h.1 r value,?_⟩
  intro i low hit
  change (changeBit _ _ _).testBit i=true at hit
  rw [changeBit_test] at hit
  by_cases eq : i=r
  · subst i; simpa using zero (by simpa using hit)
  · simpa [Finsupp.update_apply,eq] using h.2 i low (by simpa [eq] using hit)

def Info.onPos (s : Info) (r : ℕ) : Info := {s with core := s.core.onPositive r}

theorem Info.pos {s : Info} {u : Memory} (h : s.Holds u) {r : ℕ} (hr : r≤256) (on : 0<u r) :
    (s.onPos r).Holds u := ⟨Facts.positive_holds h.1 hr on,h.2⟩

/-- A tag pointer, and the linear allocation invariant for the filter's backward-growing vector array. -/
inductive Stage | free | marker | product | past | total | count | used
  deriving DecidableEq, Inhabited, Lean.ToExpr

def Stage.atPC (pc : ℕ) : Stage :=
  if pc=3866 then .marker else if pc<5778 then .free else if pc≤5784 then .product
  else if pc=5785 then .past else if pc≤6871 then .total else if pc≤7363 then .count
  else if pc≤7383 then .used else if pc≤7385 then .count else .free

def Stage.Holds : Stage → Memory → Prop
  | .free, _ => True
  | .marker, u => 257≤u 48
  | .product, u => u 48=u 206*u 161
  | .past, u => 258+u 206*u 161≤u 208
  | .total, u => 258+u 206*u 161≤u 209
  | .count, u => 258+u 229*u 161≤u 209
  | .used, u => 258+(u 229-1)*u 161≤u 209

def Stage.regs : Stage → List ℕ
  | .free => []
  | .marker => [48]
  | .product => [48,206,161]
  | .past => [208,206,161]
  | .total => [209,206,161]
  | .count | .used => [209,229,161]

private theorem transfer {s u v} (h : s.Holds u) (same : ∀ i∈s.regs, v i=u i) : Stage.Holds s v := by
  cases s <;> simp_all [Stage.Holds,Stage.regs]

def directDest : Instr → Option ℕ
  | .const d _ | .load d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _ | .emod d _ _
    | .randBit d => some d
  | _ => none

def quiet (s : Stage) (o : Instr) := (directDest o).all fun d => !s.regs.contains d

theorem exec_keep {pc : ℕ} {o : Instr} {u : Memory} {i : ℕ}
    (direct : ∀ d, directDest o=some d → i≠d) (store : ∀ p r, o=.store p r → i≠(u p).toNat) :
    (o.exec pc u).2 i=u i := by
  cases o <;> simp_all [directDest,FasterSVP.RAM.Instr.exec,Finsupp.update_apply]

private theorem quiet_holds {pc o a u} (h : a.Holds u) (q : quiet a o=true)
    (store : ∀ p r, o=.store p r → 256<(u p).toNat) : a.Holds (o.exec pc u).2 := by
  apply transfer h
  intro i hi
  apply exec_keep
  · intro d eq
    rintro rfl
    simp [quiet,eq,hi] at q
  · intro p r eq
    have low : i≤256 := by cases a <;> simp [Stage.regs] at hi <;> omega
    have := store p r eq; omega

def generalizeStage (a b : Stage) (s : Info) : Bool :=
  a==b || (a==.count && b==.used && s.core.read 161 .nonneg)

private theorem relax_stage {a b s u} (h : a.Holds u) (words : Info.Holds s u)
    (allow : generalizeStage a b s=true) : b.Holds u := by
  rcases Bool.or_eq_true_iff.mp allow with hit | hit
  · exact beq_iff_eq.mp hit ▸ h
  · obtain ⟨⟨rfl,rfl⟩,n⟩ : (a=Stage.count ∧ b=Stage.used) ∧ _ := by
      simpa only [Bool.and_eq_true,beq_iff_eq] using hit
    have nonnegative : 0≤u 161 := Facts.read_valid words.1 161 .nonneg n
    change 258+(u 229-1)*u 161≤u 209
    change 258+u 229*u 161≤u 209 at h
    rw [sub_mul,one_mul]; omega

inductive Bridge | mark | product | extend | save | beginScan | emit | advance
  deriving DecidableEq, BEq

def Bridge.source : Bridge → Stage
  | .mark | .product => .free
  | .extend => .product | .save => .past | .beginScan => .total | .emit => .count | .advance => .used

def Bridge.dest : Bridge → Stage
  | .mark => .marker | .product => .product | .extend => .past | .save => .total
  | .beginScan | .advance => .count | .emit => .used

def Bridge.op : Bridge → Instr
  | .mark => .sub 48 146 45 | .product => .mul 48 206 161 | .extend => .add 208 208 48
  | .save => .add 209 208 44 | .beginScan => .add 229 206 44
  | .emit => .sub 209 209 161 | .advance => .sub 229 229 45

def Bridge.needs (s : Info) : Bridge → Bool
  | .mark => s.core.read 146 .address && s.core.read 45 .atMostOne
  | .extend => s.core.read 208 .address
  | .save | .beginScan => s.zero.testBit 44
  | .advance => s.core.read 45 .positive && s.core.read 45 .atMostOne
  | _ => true

theorem Bridge.sound (b : Bridge) {s pc u} (words : Info.Holds s u) (h : b.source.Holds u)
    (needs : b.needs s=true) : b.dest.Holds ((b.op.exec pc u).2) := by
  have rd := Facts.read_valid words.1
  cases b
  case mark =>
    have pair := Bool.and_eq_true_iff.mp needs
    have a : 258≤u 146 := rd _ _ pair.1
    have b : u 45≤1 := rd _ _ pair.2
    simpa [Bridge.dest,Bridge.op,Stage.Holds,FasterSVP.RAM.Instr.exec] using (show 257≤u 146-u 45 by omega)
  case product => simp [Bridge.dest,Bridge.op,Stage.Holds,FasterSVP.RAM.Instr.exec,Finsupp.update_apply]
  case extend =>
    have a : 258≤u 208 := rd _ _ needs
    change u 48=u 206*u 161 at h
    simp [Bridge.dest,Bridge.op,Stage.Holds,FasterSVP.RAM.Instr.exec,Finsupp.update_apply]; omega
  case save | beginScan =>
    have zero := words.2 44 (by decide) needs
    simpa [Bridge.source,Bridge.dest,Bridge.op,Stage.Holds,FasterSVP.RAM.Instr.exec,Finsupp.update_apply,zero] using h
  case emit =>
    change 258+u 229*u 161≤u 209 at h
    simp [Bridge.dest,Bridge.op,Stage.Holds,FasterSVP.RAM.Instr.exec,Finsupp.update_apply,sub_mul]; omega
  case advance =>
    have pair := Bool.and_eq_true_iff.mp needs
    have a : 1≤u 45 := rd _ _ pair.1
    have b : u 45≤1 := rd _ _ pair.2
    simpa [Bridge.source,Bridge.dest,Bridge.op,Stage.Holds,FasterSVP.RAM.Instr.exec,Finsupp.update_apply,
      show u 45=1 by omega] using h

def bridges : List Bridge := [.mark,.product,.extend,.save,.beginScan,.emit,.advance]

def stageOK (a b : Stage) (s : Info) (o : Instr) :=
  b==.free || (generalizeStage a b s && quiet b o) ||
    bridges.any (fun x => a==x.source && b==x.dest && decide (o=x.op) && x.needs s)

theorem stage_sound {a b s o pc u} (ok : stageOK a b s o=true) (h : a.Holds u) (words : s.Holds u)
    (stores : ∀ p r, o=.store p r → 256<(u p).toNat) : b.Holds (o.exec pc u).2 := by
  rcases Bool.or_eq_true_iff.mp ok with either | hit
  · rcases Bool.or_eq_true_iff.mp either with free | same
    · obtain rfl := beq_iff_eq.mp free; trivial
    · have pair := Bool.and_eq_true_iff.mp same
      exact quiet_holds (relax_stage h words pair.1) pair.2 stores
  · obtain ⟨x,_,check⟩ := List.any_eq_true.mp hit
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,ns⟩ : ((a=x.source ∧ b=x.dest) ∧ o=x.op) ∧ _ := by
      simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using check
    exact x.sound words h ns

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShellFlow
