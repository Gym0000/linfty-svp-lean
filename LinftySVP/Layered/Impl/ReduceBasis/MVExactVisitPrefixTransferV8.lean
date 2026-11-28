import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelReadAgreement
import LinftySVP.Layered.Impl.ReduceBasis.MVRegisterRestore

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitAccess
open Algorithm Structured Kit ArrayKernel ReturningHorizonBounds
open ShortBank (Unread quiet)
open private Condition.prefix_le from LinftySVP.Layered.Impl.ReduceBasis.MVConditionFixedTop
open private ShortBank.operandCost ShortBank.unreadEffect from LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelReadAgreement

/-- Transfer a check at every fetch from a uniformly charged reference run. Initial
words on which memories disagree have more bits than the entire reference run can read. -/
theorem transferChecks {P : Program} {s z : State} {k T G} {Q : Memory → Instr → Prop}
    (quietP : P.all quiet=true) (ret : z∈(run P k s).support) (live : s.halted=false)
    (out : z.halted=false) (cash : z.time≤T) (b : State) (pc : b.pc=s.pc)
    (on : b.halted=false) (pair : Unread G T s.mem b.mem)
    (check : AtSteps P k s Q)
    (copy : ∀ {a n i}, Unread G T a n → instructionCost a i≤T → Q a i → Q n i) :
    (∃ y : State, run P k b=PMF.pure y ∧ y.pc=z.pc ∧ y.halted=false) ∧ AtSteps P k b Q := by
  induction k generalizing s b with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp ret
    exact ⟨⟨b,rfl,pc,on⟩,fun j hj => by omega⟩
  | succ k ih =>
    obtain ⟨a,first,tail⟩ := (PMF.mem_support_bind_iff _ _ _).mp ret
    change a∈(step P s).support at first
    cases fetch : P[s.pc]? with
    | none =>
      have dead : step P s=PMF.pure {s with halted:=true} := by simp [step,FasterSVP.RAM.step,live,fetch]
      rw [dead] at first
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp first
      rw [FasterSVP.RAM.run_halted _ _ _ rfl] at tail
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp tail
      contradiction
    | some i =>
      have q := List.all_eq_true.mp quietP i (List.mem_of_getElem? fetch)
      have d : i≠.halt ∧ ∀ a, i≠.randBit a := ⟨by rintro rfl; contradiction,by rintro a rfl; contradiction⟩
      have fa := step_deterministic P s i live fetch d.1 d.2
      have fb := step_deterministic P b i on (pc ▸ fetch) d.1 d.2
      rw [fa] at first
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp first
      have limit := (FasterSVP.RAM.run_time_mono P k _ z tail).trans cash
      change s.time+instructionCost s.mem i≤T at limit
      obtain ⟨next,relation⟩ := ShortBank.unreadEffect pair i s.pc (by omega)
      have hit (j) {v} (h : v∈(run P j (deterministicState s i)).support) : v∈(run P (j+1) s).support :=
        (PMF.mem_support_bind_iff _ _ _).mpr ⟨_,by change _∈(step P s).support; rw [fa]; simp,h⟩
      have p : (deterministicState b i).pc=(deterministicState s i).pc := by
        change (i.exec b.pc _).1=_; rwa [pc]
      have m : Unread G T (deterministicState s i).mem (deterministicState b i).mem := by
        change Unread _ _ _ (i.exec b.pc _).2; rwa [pc]
      obtain ⟨⟨y,rb,ep,el⟩,later⟩ := ih tail rfl (deterministicState b i) p rfl m
        (fun j h v hv => check (j+1) (by omega) v (hit j hv))
      refine ⟨⟨y,?_,ep,el⟩,?_⟩
      · change (step P b).bind _=_; rw [fb,PMF.pure_bind]; exact rb
      intro j hj v hv vl op get
      cases j with
      | zero =>
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp hv
        obtain rfl : i=op := Option.some.inj (fetch.symm.trans (pc ▸ get))
        exact copy pair (by omega) (check 0 (by omega) s (by simp [run,FasterSVP.RAM.run]) live i fetch)
      | succ j =>
        obtain ⟨mid,fst,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hv
        change mid∈(step P b).support at fst
        rw [fb] at fst
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp fst
        exact later j (by omega) v rest vl op get

theorem transferAtExecuted {t : Text} {w w' : Window} {a u z z' : Memory} {k j T G} {Q : Memory → Instr → Prop}
    (quietP : (fragment ctl (lowered t) 0).all quiet=true)
    (st : Steps w t a z k) (other : Steps w' t u z' j)
    (cash : w.unit (lowered t).size*k ≤ T) (pair : Unread G T a u)
    (src : AtSteps (fragment ctl (lowered t) 0) k (⟨0,a,false,0,0⟩ : State) Q)
    (copy : ∀ {a' b' i}, Unread G T a' b' → instructionCost a' i≤T → Q a' i → Q b' i) :
    AtSteps (fragment ctl (lowered t) 0) (Executed.count t u) (⟨0,u,false,0,0⟩ : State) Q := by
  let prog := fragment ctl (lowered t) 0
  let s : State := ⟨0,a,false,0,0⟩
  let n : State := ⟨0,u,false,0,0⟩
  obtain ⟨v,_,exitPc,vl,go⟩ := st s rfl
  have span := go prog rfl (At.self _) (lowered t).size (by simp [s])
  have reach : v∈(run prog k s).support := by rw [span.run]; simp
  have keep := transferChecks quietP reach rfl (vl rfl) ((by simpa [s] using span.time : v.time≤_).trans cash) n rfl rfl pair src copy
  obtain ⟨y,_,pc,on,exec⟩ := other n rfl
  have native := (exec prog rfl (At.self _) (lowered t).size (by simp [n])).run
  obtain ⟨y',replay,pc',on'⟩ := keep.1
  have len := Nat.le_antisymm (Condition.prefix_le native replay (by simpa [prog,n] using pc.symm) (on rfl) on')
      (Condition.prefix_le replay native (by rw [pc']; simpa [prog,s] using exitPc.symm) on' (on rfl))
  rw [Executed.of_steps other,←len]
  exact keep.2

/-- A uniform bound on steps, a terminal frame, and freedom to replace the initial
cell rule out every individual store to that cell, including stores later restored. -/
theorem store_excluded {t : Text} {P : Memory → Prop} {u : Memory} (key : ℕ) (pre : P u)
    (free : ∀ v, P (u.update key v)) (det : (fragment ctl (lowered t) 0).all quiet=true)
    (contract : ∃ b : Budget, ∀ a, P a → ∃ z k, Steps b.window t a z k ∧ k≤b.steps ∧ z key=a key) :
    AtSteps (fragment ctl (lowered t) 0) (Executed.count t u) (⟨0,u,false,0,0⟩ : State)
      (fun a i => ∀ p d, i=.store p d → (a p).toNat≠key) := by
  obtain ⟨b,rule⟩ := contract
  let prog := fragment ctl (lowered t) 0
  let T := b.window.unit (lowered t).size*b.steps
  let a := u.update key (↑(2^T : ℕ))
  have big : T<bits (a key) := by simp [a,bits,FasterSVP.RAM.bits,Nat.size_pow]
  obtain ⟨z,k,st,bd,frame⟩ := rule a (free _)
  obtain ⟨out,j,raw,_,_⟩ := rule u pre
  let s : State := ⟨0,a,false,0,0⟩
  obtain ⟨v,_,_,_,go⟩ := st s rfl
  have span := go prog rfl (At.self _) (lowered t).size (by simp [s])
  have cash : v.time≤T := (by simpa [s] using span.time : v.time≤_).trans (Nat.mul_le_mul_left _ bd)
  refine transferAtExecuted (Q := fun a i => ∀ p d, i=.store p d → (a p).toNat≠key)
    det st raw (Nat.mul_le_mul_left _ bd) (G := {key}) ?_ ?_ ?_
  · intro i
    by_cases h : i=key
    · subst i; exact Or.inr ⟨by simp,big⟩
    · exact Or.inl (by simp [a,Finsupp.update_apply,h])
  · rintro i hi x hx live _ fetch p d rfl eq
    let o : Instr := .store p d
    let y := deterministicState x o
    have reached : y∈(run prog (i+1) s).support := by
      rw [show i+1=i+(1:ℕ) from rfl,run_add]
      exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨x,hx,by rw [run_one,(step_deterministic prog x o live fetch (by simp [o]) (by simp [o]))]; simp [y]⟩
    have same := RegisterRestore.every_prefix st key frame (lt_of_le_of_lt (Nat.mul_le_mul_left _ bd) big)
      (i+1) (by omega) y reached
    change (x.mem.update (x.mem p).toNat (x.mem d)) key=a key at same
    simp [eq,Finsupp.update_apply] at same
    have ⟨e,he⟩ := (run prog (k-(i+1)) y).support_nonempty
    have endReach : e∈(run prog k s).support := by
      rw [show k=i+1+(k-(i+1)) by omega,run_add]
      exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨_,reached,he⟩
    rw [span.run] at endReach
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp endReach
    have ct := (FasterSVP.RAM.run_time_mono _ _ _ _ he).trans cash
    change x.time+instructionCost x.mem (.store p d)≤T at ct
    have small := ShortBank.operandCost x.mem (.store p d) _ (by simp [operands] : x.mem d ∈ _)
    rw [same] at small
    omega
  · rintro a' b' _ eqs cost ok p d rfl
    have small := ShortBank.operandCost a' (.store p d) _ (by simp [operands] : a' p ∈ _)
    rw [((eqs p).resolve_right (by rintro ⟨_,h⟩; omega))]; exact ok p d rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.VisitAccess
