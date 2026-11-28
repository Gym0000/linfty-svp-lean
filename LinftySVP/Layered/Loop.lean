import LinftySVP.Layered.Triple
import LinftySVP.Layered.Model

/-! A counted loop obtains its stopping certificate from the heap-level body
transition. The body carries a bound on its own instruction fuel. -/

noncomputable section
namespace LinftySVP.Layered
open Algorithm Structured Constructors Resources ResourceRulesReturning
variable {α : Type*} {ctl r n K L A W : ℕ} {body : Stmt} {env : Envelope}

abbrev BoundedBody (ctl : ℕ) (body : Stmt) (K : ℕ) :=
  {c : Returning ctl body (fun _ => True) // ∀ s, c.bound s ≤ K}

structure CountInvariant (α : Type*) where
  rep : α → HProp
  decode : Memory → α
  guard : α → Bool
  count : α → ℕ

namespace CountInvariant
variable (C : CountInvariant α)
def entry (m : Memory) : Prop := ∃ x, holds (C.rep x) m
def successors (rel : α → α → Prop) (x : α) : HProp :=
  hexists fun y h => rel x y ∧ C.rep y h

structure Valid (ctl r n : ℕ) : Prop where
  unique : ∀ x m, holds (C.rep x) m → C.decode m = x
  test : ∀ x h, C.rep x h → ∃ v, h r = some v ∧ decide (0 < v) = C.guard x
  transfer : ∀ x, AllowsTransfer (C.rep x) ctl
  bounded : ∀ x, C.count x ≤ n
  positive : ∀ x, C.guard x = true → 0 < C.count x

private def rank (r : ℕ) (m : Memory) := if 0 < m r then C.count (C.decode m) else 0

private structure Ranked (c : Returning ctl body (fun _ => True)) (r : ℕ)
    (inv : Memory → Prop) (rank : Memory → ℕ) (K : ℕ) : Prop where
  positive : ∀ m, inv m → (0 < m r ↔ 0 < rank m)
  preserve : ∀ s, inv s.mem → 0 < s.mem r → ∀ z ∈ (c.law (Returning.loopTest r s)).support,
    inv (Returning.loopReturn ctl s z.2).mem
  decrease : ∀ s, inv s.mem → 0 < s.mem r → ∀ z ∈ (c.law (Returning.loopTest r s)).support,
    rank (Returning.loopReturn ctl s z.2).mem < rank s.mem
  steps : ∀ s, inv s.mem → 0 < s.mem r → c.bound (Returning.loopTest r s) ≤ K

private theorem ranked (c : BoundedBody ctl body K) (ok : C.Valid ctl r n)
    {rel : α → α → Prop} (decreases : ∀ x, C.guard x = true → ∀ y, rel x y → C.count y < C.count x)
    (bodyPost : ∀ x, FramedPost c.val (guarded (C.rep x) r true) (C.successors rel x)) :
    Ranked c.val r C.entry (C.rank r) K := by
  have guard_eq x m (hx : holds (C.rep x) m) := guard_of_holds (ok.test x) hx
  have next s x (hx : holds (C.rep x) s.mem) (pos : 0 < s.mem r) z
      (hz : z ∈ (c.val.law (Returning.loopTest r s)).support) :
      ∃ y, holds (C.rep y) (Returning.loopReturn ctl s z.2).mem ∧ C.count y < C.count x := by
    have owned h (hh : C.rep x h) : ∃ v, h r = some v := by
      obtain ⟨v,hv,_⟩ := ok.test x h hh
      exact ⟨v,hv⟩
    have gh := holds_guarded owned (F := emp) (by simpa using hx)
    have out := bodyPost x (Returning.loopTest r s) emp (by simpa [pos] using gh) z hz
    rw [sep_emp] at out
    obtain ⟨d,y,hy,rep⟩ := out
    have before : holds (C.rep y ∗ emp) z.2.mem := by simpa using (show holds (C.rep y) _ from ⟨d,rep⟩)
    refine ⟨y, by simpa using holds_transfer (ok.transfer y) before, ?_⟩
    exact decreases x (by simpa [pos] using (guard_eq x _ hx).symm) y hy
  refine ⟨?_, ?_, ?_, fun s _ _ => c.property _⟩
  · rintro m ⟨x,hx⟩
    by_cases pos : 0 < m r
    · simp [rank,pos,ok.unique x m hx,ok.positive x (by simpa [pos] using (guard_eq x m hx).symm)]
    · simp [rank,pos]
  · rintro s ⟨x,hx⟩ pos z hz
    obtain ⟨y,hy,_⟩ := next s x hx pos z hz
    exact ⟨y,hy⟩
  · rintro s ⟨x,hx⟩ pos z hz
    obtain ⟨y,hy,lt⟩ := next s x hx pos z hz
    unfold rank
    rw [ite_eq_left pos, ok.unique x _ hx, ok.unique y _ hy]
    split <;> omega

def returning (c : BoundedBody ctl body K) (ok : C.Valid ctl r n) {rel : α → α → Prop}
    (decreases : ∀ x, C.guard x = true → ∀ y, rel x y → C.count y < C.count x)
    (bodyPost : ∀ x, FramedPost c.val (guarded (C.rep x) r true) (C.successors rel x)) :
    Returning ctl (.whilePos r body) C.entry :=
  let h := C.ranked c ok decreases bodyPost
  (Returning.whileOn
    (c.val.strengthen (pre' := fun m => C.entry m ∧ 0 < m r) (fun _ _ => trivial))
    (C.rank r) K h.positive h.preserve h.decrease h.steps n).strengthen
    (fun m hm => ⟨hm, by unfold rank; split <;> first | exact ok.bounded _ | omega⟩)

/-- Induction on the remaining iteration budget in the same placed program.
Each body returns at its own count before the two-instruction back edge. -/
theorem returning_prefix (c : BoundedBody ctl body K) (ok : C.Valid ctl r n) {rel : α → α → Prop}
    (decreases : ∀ x, C.guard x = true → ∀ y, rel x y → C.count y < C.count x)
    (bodyPost : ∀ x, FramedPost c.val (guarded (C.rep x) r true) (C.successors rel x))
    (bodyPrefix : ∀ x, FragmentPrefix c.val (guarded (C.rep x) r true) L env)
    (prices : ∀ x, BranchPrice (C.rep x) ctl r L A W env) (x : α) :
    FragmentPrefix (C.returning c ok decreases bodyPost) (C.rep x) L env := by
  intro prog s F hs live placed place cells width hc hw
  let cb := c.val.strengthen (pre' := fun m => C.entry m ∧ 0 < m r) (fun _ _ => trivial)
  have iterate (j : ℕ) (x : α) (s : State) (hs : holds (C.rep x ∗ F) s.mem)
      (live : s.halted = false) (placed : At prog s.pc (fragment ctl (.whilePos r body) s.pc))
      (place : s.pc+(.whilePos r body : Stmt).size ≤ L) (enough : C.count x ≤ j) :
      Continues prog s (Returning.whileLaw cb j s) cells width := by
    induction j generalizing x s with
    | zero =>
      have off : ¬0 < s.mem r := by
        intro pos
        have hg := guard_of_holds (ok.test x) (holds_left hs)
        have := ok.positive x (by simpa [pos] using hg.symm)
        omega
      exact loop_exit_prefix placed live off (((prices x).cells _ (holds_left hs).choose_spec).trans_le hc)
        ((prices x).literal.trans hw)
    | succ j ih =>
      have regs := ((prices x).cells _ (holds_left hs).choose_spec).trans_le hc
      have oneWidth := (prices x).literal.trans hw
      by_cases pos : 0 < s.mem r
      · obtain ⟨head,_,placedBody,placedBack⟩ := placed.whileParts
        let u := Returning.loopTest r s
        have pc : u.pc = s.pc+3 := by simp [u,Returning.loopTest,testState_pc,pos]
        have guardedInput : holds (guarded (C.rep x) r true ∗ F) u.mem := by
          have g := holds_guarded (r := r) (fun h hh => by
            obtain ⟨v,hv,_⟩ := ok.test x h hh
            exact ⟨v,hv⟩) hs
          simpa [pos,u] using g
        have size := place
        change s.pc + (body.size+5) ≤ L at size
        have bodyRule := bodyPrefix x prog u F guardedInput rfl (by simpa only [pc] using placedBody)
          (by omega) cells width hc hw
        let rest := fun t => (Returning.whileLaw cb j (Returning.loopReturn ctl s t)).map
          fun w => (2+w.1,w.2)
        have after := bodyRule.bind (b := rest) (by
          intro z hz
          obtain ⟨d,l,f,⟨y,hxy,hy⟩,hf,disj,union⟩ := bodyPost x u F guardedInput z hz
          have carried : holds (C.rep y ∗ F) (Returning.loopReturn ctl s z.2).mem :=
            holds_transfer (ok.transfer y) ⟨d,l,f,hy,hf,disj,union⟩
          have hg := guard_of_holds (ok.test x) (holds_left hs)
          have dec := decreases x (by simpa [pos] using hg.symm) y hxy
          have atBack : At prog z.2.pc [.const ctl 1,.jmpPos ctl s.pc] := by
            simpa only [c.val.return_pc u trivial z hz,pc] using placedBack
          have running := c.val.running u trivial rfl z hz
          exact Continues.prepend (run_transfer prog ctl s.pc z.2 running atBack)
            (transfer_prefix prog z.2 ctl s.pc cells width running atBack (by omega) oneWidth)
            (ih y _ carried rfl (by simpa only [transfer_pc] using placed)
              (by simpa only [transfer_pc] using place) (by omega)))
        have complete := Continues.prepend (test_run live head)
          (one prog s _ cells width head (show r < cells by omega)) after
        simpa only [Returning.whileLaw,ite_eq_left pos, cb, Returning.strengthen, rest, u,
          PMF.map_bind,PMF.map_comp, Function.comp_def, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
          show 1+2=3 from rfl] using complete
      · simpa only [Returning.whileLaw,ite_eq_right pos] using loop_exit_prefix placed live pos regs oneWidth
  exact iterate n x s hs live placed place (ok.bounded x)

theorem framed_guard (ok : C.Valid ctl r n) {x : α} {m : Memory} {F : HProp}
    (hs : holds (C.rep x ∗ F) m) : holds (guarded (C.rep x) r (C.guard x) ∗ F) m := by
  rw [← guard_of_holds (ok.test x) (holds_left hs)]
  apply holds_guarded _ hs
  intro h hh
  obtain ⟨v,hv,_⟩ := ok.test x h hh
  exact ⟨v,hv⟩

theorem exit_rep (ok : C.Valid ctl r n) {x : α} {s : State} {F : HProp}
    (hs : holds (C.rep x ∗ F) s.mem) (off : C.guard x = false) :
    holds (guarded (C.rep x) r false ∗ F) (loopExit ctl r body s).mem := by
  have out : holds (C.rep x ∗ F) (loopExit ctl r body s).mem := holds_transfer (ok.transfer x) hs
  simpa only [off] using C.framed_guard ok out

theorem exit_time {x : α} {s : State} (bounds : BranchPrice (C.rep x) ctl r L A W env)
    (hs : holds (C.rep x) s.mem) (place : s.pc + body.size + 5 ≤ L) :
    (loopExit ctl r body s).time ≤ s.time + 3*price A W := by
  have head := bounds.test_time hs (target := s.pc+3) (by omega)
  have tail := bounds.transfer_time hs (testState r (s.pc+3) s) place
  unfold loopExit
  omega

theorem zero_guard (ok : C.Valid ctl r n) {x : α} (zero : C.count x ≤ 0) : C.guard x = false := by
  cases h : C.guard x
  · rfl
  · have := ok.positive x h
    omega

theorem whileLaw_post (c : BoundedBody ctl body K) (ok : C.Valid ctl r n)
    {rel : α → α → Prop} (decreases : ∀ x, C.guard x = true → ∀ y, rel x y → C.count y < C.count x)
    (bodyPost : ∀ x, FramedPost c.val (guarded (C.rep x) r true) (C.successors rel x))
    (j : ℕ) (x : α) (s : State) (F : HProp) (hs : holds (C.rep x ∗ F) s.mem)
    (enough : C.count x ≤ j) (z : ℕ × State)
    (hz : z ∈ (Returning.whileLaw (c.val.strengthen (pre' := fun m => C.entry m ∧ 0 < m r)
      (fun _ _ => trivial)) j s).support) : ∃ y, holds (guarded (C.rep y) r false ∗ F) z.2.mem := by
  induction j generalizing x s z with
  | zero =>
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    exact ⟨x,C.exit_rep ok hs (C.zero_guard ok enough)⟩
  | succ j ih =>
    have test := guard_of_holds (ok.test x) (holds_left hs)
    by_cases pos : 0 < s.mem r
    · rw [Returning.whileLaw,ite_eq_left pos] at hz
      obtain ⟨u,hu,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
      obtain ⟨last,hrest,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      have on : C.guard x = true := by simpa [pos] using test.symm
      obtain ⟨d,l,f,⟨y,hxy,hy⟩,hf,disj,union⟩ := bodyPost x (Returning.loopTest r s) F
        (by simpa only [on,Returning.loopTest_mem] using C.framed_guard ok hs) u hu
      have carried := holds_transfer (ok.transfer y) (F := F) (m := u.2.mem) ⟨d,l,f,hy,hf,disj,union⟩
      have smaller := decreases x on y hxy
      exact ih y (Returning.loopReturn ctl s u.2) carried (by omega) last hrest
    · rw [Returning.whileLaw,ite_eq_right pos] at hz
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
      exact ⟨x,C.exit_rep ok hs (by simpa [pos] using test.symm)⟩

end CountInvariant

namespace Countdown
variable {ι : Type*}

end Countdown
end LinftySVP.Layered
