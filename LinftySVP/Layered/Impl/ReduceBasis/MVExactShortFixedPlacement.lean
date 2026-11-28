import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortSourceBasic

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel ReturningHorizonBounds

private theorem shifted (i : Instr) (base pc : ℕ) (u : Memory) :
    ((relocate base i).exec (base+pc) u).1=base+(i.exec pc u).1 ∧
    ((relocate base i).exec (base+pc) u).2=(i.exec pc u).2 := by
  cases i <;> simp [relocate,FasterSVP.RAM.Instr.exec,Nat.add_assoc]
  split <;> simp [Nat.add_assoc]

private theorem checkedPlacement {P Q : Program} {s z : State} {k base : ℕ}
    (ret : z∈(run P k s).support) (live : s.halted=false) (out : z.halted=false)
    (access : AtSteps P k s indirect) (b : State) (pc : b.pc=base+s.pc)
    (on : b.halted=false) (mem : b.mem=s.mem) (placed : At Q base (P.map (relocate base))) :
    AtSteps Q k b indirect := by
  induction k generalizing s b with
  | zero => intro j hj; omega
  | succ n ih =>
    obtain ⟨mid,first,tail⟩ := (PMF.mem_support_bind_iff _ _ _).mp ret
    change mid∈(step P s).support at first
    obtain ⟨i,fetch⟩ := fetchOfLiveTail first tail live out
    have ok := access 0 (by omega) s (by simp [run,FasterSVP.RAM.run]) live i fetch
    have det : i≠.halt ∧ ∀ r, i≠.randBit r := ⟨by rintro rfl; exact ok,by rintro r rfl; exact ok⟩
    have firstA := step_deterministic P s i live fetch det.1 det.2
    rw [firstA] at first
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp first
    let o := relocate base i
    have look : (P.map (relocate base))[s.pc]?=some o := by simp [fetch,o]
    have get : Q[b.pc]?=some o := by
      rw [pc,placed s.pc (List.getElem?_eq_some_iff.mp look).choose,look]
    have d : o≠.halt ∧ ∀ r, o≠.randBit r := by cases i <;> simp_all [o,relocate,indirect]
    have succO := shifted i base s.pc s.mem
    have pc' : (deterministicState b o).pc=base+(deterministicState s i).pc := by
      change (o.exec b.pc b.mem).1=_; rw [pc,mem]; exact succO.1
    have mem' : (deterministicState b o).mem=(deterministicState s i).mem := by
      change (o.exec b.pc b.mem).2=_; rw [pc,mem]; exact succO.2
    have rest : AtSteps P n (deterministicState s i) indirect := by
      intro j hj x hx; apply access (j+1) (by omega) x
      exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨_,by change _∈(step P s).support; rw [firstA]; simp,hx⟩
    intro j hj x hx liveX ins read
    cases j with
    | zero =>
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hx
      obtain rfl := Option.some.inj (read.symm.trans get)
      rw [mem]; cases i <;> exact ok
    | succ j =>
      obtain ⟨mid,beg,rem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
      change mid∈(step Q b).support at beg
      rw [(step_deterministic Q b o on get d.1 d.2)] at beg
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp beg
      exact (ih tail rfl rest (deterministicState b o) pc' rfl mem') j (by omega) x rem liveX ins read

def PlacedFixed (t : Text) (u : Memory) (n : ℕ) : Prop :=
  ∀ s : State, s.mem=u → s.halted=false → ∀ prog,
    At prog s.pc (fragment ctl (lowered t) s.pc) → AtSteps prog n s indirect

theorem placeFixed {t u v n w} (st : Steps w t u v n)
    (source : AtSteps (fragment ctl (lowered t) 0) n (⟨0,u,false,0,0⟩ : State) indirect) :
    PlacedFixed t u n := by
  let a : State := ⟨0,u,false,0,0⟩
  let P := fragment ctl (lowered t) 0
  obtain ⟨z,_,_,on,go⟩ := st a rfl
  have finish := (go P rfl (At.self _) (lowered t).size (by simp [a])).run
  intro s mem live Q placed
  apply checkedPlacement (P := P) (s := a) (z := z) (base := s.pc) (by rw [finish]; simp) rfl (on rfl)
    source s (by simp [a]) live mem
  simpa [P,←fragment_relocate] using placed

theorem PlacedFixed.seq {w a b u v j k} (left : PlacedFixed a u j) (st : Steps w a u v j)
    (right : PlacedFixed b v k) : PlacedFixed (.seq a b) u (j+k) := by
  intro s mem on P placed
  obtain ⟨x,m,pc,live,go⟩ := st s mem
  have sep := (go _ on placed.first (s.pc+(lowered a).size) le_rfl).run
  intro i small state reached
  by_cases early : i<j
  · exact left s mem on P placed.first i early state reached
  · rw [show i=j+(i-j) by omega,run_add,sep,PMF.pure_bind] at reached
    exact right x m (live on) P (pc ▸ placed.second) (i-j) (by omega) state reached

theorem PlacedFixed.congr {s t u n} (eq : Grid.Link.Equiv s t) (h : PlacedFixed s u n) : PlacedFixed t u n :=
  fun a hm on p hp => h a hm on p ((eq a.pc).symm ▸ hp)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
