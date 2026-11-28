import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelBankSync

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel ReturningHorizonBounds
open private Condition.prefix_le from LinftySVP.Layered.Impl.ReduceBasis.MVConditionFixedTop

/-- Cells at which two memories can still differ hold an unaffordable word in the first memory. -/
def Unread (cells : Finset ℕ) (T : ℕ) (a b : Memory) : Prop :=
  ∀ i, b i=a i ∨ i∈cells ∧ T<bits (a i)

private theorem Unread.write {G T a b} (h : Unread G T a b) (i : ℕ) (z : ℤ) :
    Unread G T (a.update i z) (b.update i z) := by
  intro k
  by_cases eq : k=i
  · subst k; exact Or.inl (by simp)
  · simpa only [Finsupp.update_apply,ite_eq_right eq] using h k

private theorem operandCost (m : Memory) (i : Instr) : ∀ z∈operands m i, bits z ≤ instructionCost m i := by
  cases i <;> simp [operands,instructionCost,FasterSVP.RAM.Instr.cost,bits]
  all_goals first | omega | (constructor <;> nlinarith)

private theorem unreadEffect {G T a b} (h : Unread G T a b) (i : Instr) (pc : ℕ)
    (cost : instructionCost a i ≤ T) :
    (i.exec pc b).1=(i.exec pc a).1 ∧ Unread G T (i.exec pc a).2 (i.exec pc b).2 := by
  have eq (j : ℕ) (hit : a j∈operands a i) : b j=a j :=
    (h j).resolve_right (fun bad => (Nat.not_lt_of_ge ((operandCost a i _ hit).trans cost)) bad.2)
  cases i with
  | load dst p =>
    have val := eq (a p).toNat (by simp [operands])
    simp only [FasterSVP.RAM.Instr.exec,(eq p (by simp [operands])),val]
    exact ⟨trivial,h.write _ _⟩
  | store p v =>
    simp only [FasterSVP.RAM.Instr.exec,(eq p (by simp [operands])),eq v (by simp [operands])]
    exact ⟨trivial,h.write _ _⟩
  | jmpPos r target =>
    simp only [FasterSVP.RAM.Instr.exec,(eq r (by simp [operands]))]; exact ⟨trivial,h⟩
  | const d z => exact ⟨rfl,h.write _ _⟩
  | halt | randBit _ => exact ⟨rfl,h⟩
  | add d u v | sub d u v | mul d u v | ediv d u v | emod d u v =>
    simp only [FasterSVP.RAM.Instr.exec,(eq u (by simp [operands])),eq v (by simp [operands])]
    exact ⟨trivial,h.write _ _⟩

def quiet : Instr → Bool
  | .randBit _ | .halt => false
  | _ => true

private theorem unreadReplay {P : Program} (noCoin : P.all quiet=true) {s z : State} {k T G}
    (ret : z∈(run P k s).support) (live : s.halted=false) (out : z.halted=false) (cash : z.time ≤ T)
    (b : State) (pc : b.pc=s.pc) (on : b.halted=false) (pair : Unread G T s.mem b.mem) :
    ∃ y : State, run P k b=PMF.pure y ∧ y.pc=z.pc ∧ y.halted=false ∧ Unread G T z.mem y.mem := by
  induction k generalizing s b with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp ret
    exact ⟨b,rfl,pc,on,pair⟩
  | succ k ih =>
    obtain ⟨a,first,tail⟩ := (PMF.mem_support_bind_iff _ _ _).mp ret
    change a∈(step P s).support at first
    obtain ⟨i,fetch⟩ := fetchOfLiveTail first tail live out
    have ok := List.all_eq_true.mp noCoin i (List.mem_of_getElem? fetch)
    have det : i≠.halt ∧ ∀ a, i≠.randBit a := ⟨by rintro rfl; contradiction,by rintro a rfl; contradiction⟩
    rw [step_deterministic _ _ _ live fetch det.1 det.2] at first
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp first
    have budget := (FasterSVP.RAM.run_time_mono _ k _ _ tail).trans cash
    change s.time+instructionCost s.mem i ≤ T at budget
    obtain ⟨next,eq⟩ := unreadEffect pair i s.pc (by omega)
    have p : (deterministicState b i).pc=(deterministicState s i).pc := by
      change (i.exec b.pc b.mem).1=_; rw [pc]; exact next
    have m : Unread G T (deterministicState s i).mem (deterministicState b i).mem := by
      change Unread _ _ _ (i.exec b.pc b.mem).2; rw [pc]; exact eq
    obtain ⟨y,go,endPc,yl,h⟩ := ih tail rfl _ p rfl m
    refine ⟨y,?_,endPc,yl,h⟩
    change (step _ b).bind _=_
    rw [step_deterministic _ _ _ on (pc ▸ fetch) det.1 det.2,PMF.pure_bind]
    exact go

/-- Varying only cells whose initial words exceed the total charged time
preserves the executable path and every returned word outside those cells. -/
theorem unreadSteps {G T rawWin win t a b x y i j}
    (det : (fragment ctl (lowered t) 0).all quiet=true) (src : Steps rawWin t a x i) (dst : Steps win t b y j)
    (cash : rawWin.unit (lowered t).size*i ≤ T) (relation : Unread G T a b) : i=j ∧ Unread G T x y := by
  let P := fragment ctl (lowered t) 0
  let s : State := ⟨0,a,false,0,0⟩
  let n : State := ⟨0,b,false,0,0⟩
  obtain ⟨u,mu,pu,lu,gu⟩ := src s rfl
  obtain ⟨v,mv,pv,lv,gv⟩ := dst n rfl
  have span := gu P rfl (At.self _) (lowered t).size (by simp [s])
  have physical := (gv P rfl (At.self _) (lowered t).size (by simp [n])).run
  have fee : u.time ≤ T := (by simpa only [s,Nat.zero_add] using span.time : u.time ≤ _).trans cash
  obtain ⟨v',other,same,on,agree⟩ := unreadReplay det (s := s) (z := u) (by rw [span.run]; simp)
    rfl (lu rfl) fee n rfl rfl relation
  have eq := Nat.le_antisymm (Condition.prefix_le physical other (by simpa [P,n] using pv.symm) (lv rfl) on)
    (Condition.prefix_le other physical (by (rw [same]; simpa [P,s] using pu.symm)) on (lv rfl))
  subst j
  have identical : v'=v := (PMF.mem_support_pure_iff _ _).mp (physical ▸ (by rw [other]; simp : v'∈(run P i n).support))
  exact ⟨rfl,by simpa only [mu,identical,mv] using agree⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
