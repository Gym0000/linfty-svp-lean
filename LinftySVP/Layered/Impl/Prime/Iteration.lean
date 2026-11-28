import LinftySVP.Layered.Impl.Prime.Execution

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Constructors Resources ResourceRulesReturning LinkedBounds Kit
open scoped Classical

private abbrev addr (r : Fin 256) := bank.address 0 r

/-- A countdown iteration may end the search early. The continuation law is
indexed by the actual post-body memory after the compiler's back edge. -/
structure Iteration (α β : Type) (w : Window) (r : Fin 256) (t : Text) (K : ℕ) where
  inv : Memory → Prop
  outcome : Memory → PMF α
  read : Memory → α
  bodyPost : Memory → Memory → Prop
  body : ∀ m, inv m → 0 < m (addr r) → Execution w t m K (outcome m) read (bodyPost m)
  final : Memory → PMF β
  decode : Memory → β
  post : Memory → Prop
  resume : Memory → α → PMF β
  progress : ∀ m, inv m → 0 < m (addr r) → ∀ u, bodyPost m u → inv (u.update ctl 1) ∧
    ((u.update ctl 1) (addr r)).toNat < (m (addr r)).toNat ∧ final (u.update ctl 1) = resume m (read u)
  advance : ∀ m, inv m → 0 < m (addr r) → (outcome m).bind (resume m) = final m
  stop : ∀ m, inv m → ¬0 < m (addr r) → post (m.update ctl 1) ∧ final m = PMF.pure (decode (m.update ctl 1))
  bankRoom : ctl < w.hi
  word : ∀ m, inv m → bits (m (addr r)) ≤ (w.env 0).width

namespace Iteration
variable {α β : Type} {w : Window} {r : Fin 256} {t : Text} {K : ℕ}
variable (d : Iteration α β w r t K)

private def bodyCall : Returning ctl (lowered t) (fun m => d.inv m ∧ 0 < m (addr r)) :=
  Execution.select (t := t) (fun m h => (d.body m h.1 h.2).exec)

private theorem selected (s : State) (h : d.inv s.mem) (pos : 0 < s.mem (addr r)) :
    d.bodyCall.law (Returning.loopTest (addr r) s) = (d.body s.mem h pos).exec.law (Returning.loopTest (addr r) s) := by
  exact Execution.select_law (t := t) (P := fun m => d.inv m ∧ 0 < m (addr r))
    (fun m h => (d.body m h.1 h.2).exec) (Returning.loopTest (addr r) s) ⟨h,pos⟩

private theorem next (s : State) (h : d.inv s.mem) (pos : 0 < s.mem (addr r)) (u : ℕ × State)
    (hu : u ∈ (d.bodyCall.law (Returning.loopTest (addr r) s)).support) :
    d.inv (Returning.loopReturn ctl s u.2).mem ∧
    (((Returning.loopReturn ctl s u.2).mem) (addr r)).toNat < (s.mem (addr r)).toNat ∧
    d.final (Returning.loopReturn ctl s u.2).mem = d.resume s.mem (d.read u.2.mem) := by
  rw [d.selected s h pos] at hu
  exact d.progress _ h pos _ ((d.body _ h pos).after (Returning.loopTest (addr r) s) rfl u hu)

private def run (j : ℕ) := Returning.whileOn d.bodyCall (fun m => (m (addr r)).toNat) K
  (fun _ _ => by omega) (fun s h pos u hu => (d.next s h pos u hu).1)
  (fun s h pos u hu => (d.next s h pos u hu).2.1)
  (fun s h pos => by
    exact (Execution.select_bound (t := t) (P := fun m => d.inv m ∧ 0 < m (addr r)) _
      (Returning.loopTest (addr r) s) ⟨h,pos⟩).le.trans ((d.body s.mem h pos).bounded _ rfl)) j

private theorem values (j : ℕ) (s : State) (h : d.inv s.mem) (enough : (s.mem (addr r)).toNat ≤ j) :
    let law := Returning.whileLaw d.bodyCall j s
    (∀ z ∈ law.support, d.post z.2.mem) ∧ law.map (fun z => d.decode z.2.mem) = d.final s.mem := by
  have offRule (s : State) (h : d.inv s.mem) (off : ¬0 < s.mem (addr r)) :
      let z : ℕ × State := (3,loopExit ctl (addr r) (lowered t) s)
      (∀ v ∈ (PMF.pure z).support, d.post v.2.mem) ∧
        (PMF.pure z).map (fun v => d.decode v.2.mem) = d.final s.mem := by
    obtain ⟨hp,eqn⟩ := d.stop _ h off
    exact ⟨fun v hv => (PMF.mem_support_pure_iff ..).mp hv ▸ hp,by rw [PMF.pure_map,eqn]; rfl⟩
  induction j generalizing s with
  | zero => exact offRule s h (by omega)
  | succ j ih =>
    by_cases pos : 0 < s.mem (addr r)
    · rw [Returning.whileLaw,ite_eq_left pos]
      let a := Returning.loopTest (addr r) s
      have again (u : ℕ × State) (hu : u ∈ (d.bodyCall.law a).support) :=
        ih (Returning.loopReturn ctl s u.2) (d.next s h pos u hu).1 (by have := (d.next s h pos u hu).2.1; omega)
      constructor
      · intro z hz
        obtain ⟨u,hu,hm⟩ := (PMF.mem_support_bind_iff ..).mp hz
        obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hm
        exact (again u hu).1 v hv
      · apply Eq.trans _ (d.advance _ h pos)
        rw [PMF.map_bind]
        have bodyLaw := (d.body _ h pos).distribution a rfl
        rw [← d.selected s h pos] at bodyLaw
        apply Eq.trans _ (congrArg (fun law => PMF.bind law (d.resume s.mem)) bodyLaw)
        rw [PMF.bind_map]
        apply bind_congr_support
        intro u hu
        exact (by rw [PMF.map_comp]; exact (again u hu).2.trans (d.next s h pos u hu).2.2)
    · simpa only [Returning.whileLaw,ite_eq_right pos] using offRule s h pos

private theorem prices (L : ℕ) (m : Memory) (h : d.inv m) :
    BranchPrice ((addr r) ↦ₕ m (addr r)) ctl (addr r) L (addressBits (max w.hi L)) (w.env L).width (w.env L) := by
  have bankRoom := d.bankRoom
  have rr : addr r < ctl := by rw [show addr r = r.val from Nat.zero_add _]; exact r.isLt
  have one : 1 ≤ (w.env L).width := by simp [Window.env]
  refine ⟨by omega,fun _ _ => ?_,one,?_,fun _ _ => ?_,one⟩
  · apply lt_of_le_of_lt _ (Nat.lt_size_self (max w.hi L))
    exact max_le (le_max_right ..) ((max_le bankRoom.le (rr.le.trans bankRoom.le)).trans (le_max_left ..))
  · rintro heap eqn
    refine ⟨_,?_,(d.word m h).trans (width_mono w L)⟩
    rw [show heap = _ from eqn]; simp [Heap.slice]
  · exact max_lt bankRoom (rr.trans bankRoom)

private theorem point (m : Memory) (i : ℕ) : holds (i ↦ₕ m i) m :=
  ⟨{i},Heap.slice_congr fun _ ha => Finset.mem_singleton.mp ha ▸ rfl⟩

private theorem times (L j : ℕ) (s : State) (h : d.inv s.mem) (enough : (s.mem (addr r)).toNat ≤ j)
    (place : s.pc+(lowered t).size+5 ≤ L) (z : ℕ × State)
    (hz : z ∈ (Returning.whileLaw d.bodyCall j s).support) :
    z.2.time ≤ s.time+w.unit L*(j*(K+3)+3) := by
  have off (s : State) (h : d.inv s.mem) (place : s.pc+(lowered t).size+5 ≤ L) :
      (loopExit ctl (addr r) (lowered t) s).time ≤ s.time+w.unit L*3 := by
    have P := d.prices L s.mem h
    have slot := point s.mem (addr r)
    have ht := P.test_time slot (target := s.pc+3) (by omega)
    have hb := P.transfer_time slot (testState (addr r) (s.pc+3) s) place
    change (transfer ctl (s.pc+(lowered t).size+5) _).time ≤ _
    change _ ≤ _+w.unit L at ht
    change _ ≤ _+2*w.unit L at hb
    omega
  induction j generalizing s z with
  | zero => obtain rfl := (PMF.mem_support_pure_iff ..).mp hz; simpa only [Nat.zero_mul,Nat.zero_add] using off s h place
  | succ j ih =>
    by_cases pos : 0 < s.mem (addr r)
    · rw [Returning.whileLaw,ite_eq_left pos] at hz
      obtain ⟨u,hu,hm⟩ := (PMF.mem_support_bind_iff ..).mp hz
      obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hm
      let a := Returning.loopTest (addr r) s
      have pc : a.pc = s.pc+3 := by simp [a,Returning.loopTest,testState_pc,pos]
      have P := d.prices L s.mem h
      have slot := point s.mem (addr r)
      have ht : a.time ≤ s.time+w.unit L := P.test_time slot (by omega)
      let sub := d.body s.mem h pos
      have body := sub.time L a rfl rfl (by omega) u (by rwa [← d.selected s h pos])
      have back : (Returning.loopReturn ctl s u.2).time ≤ u.2.time+2*w.unit L :=
        P.transfer_time slot u.2 (by omega)
      have step := d.next s h pos u hu
      have rest := ih (Returning.loopReturn ctl s u.2) step.1 (by have := step.2.1; omega)
        (by simpa only [Returning.loopReturn_pc] using place) v hv
      dsimp only
      rw [show w.unit L*((j+1)*(K+3)+3) = w.unit L*K+3*w.unit L+w.unit L*(j*(K+3)+3) by ring]
      omega
    · rw [Returning.whileLaw,ite_eq_right pos] at hz
      obtain rfl := (PMF.mem_support_pure_iff ..).mp hz
      exact (off s h place).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)

private theorem prefixes (L j : ℕ) (prog : Program) (s : State) (h : d.inv s.mem)
    (enough : (s.mem (addr r)).toNat ≤ j) (live : s.halted = false)
    (placed : At prog s.pc (fragment ctl (.whilePos (addr r) (lowered t)) s.pc))
    (place : s.pc+(lowered t).size+5 ≤ L) (cells width : ℕ) (hc : w.hi ≤ cells) (hw : (w.env L).width ≤ width) :
    Continues prog s (Returning.whileLaw d.bodyCall j s) cells width := by
  have rr : max ctl (addr r) < cells := (max_lt d.bankRoom ((show addr r < ctl by rw [show addr r = r.val from Nat.zero_add _]; exact r.isLt).trans d.bankRoom)).trans_le hc
  have one : 1 ≤ width := (show 1 ≤ (w.env L).width by simp [Window.env]).trans hw
  induction j generalizing s with
  | zero => exact loop_exit_prefix placed live (by omega) rr one
  | succ j ih =>
    by_cases pos : 0 < s.mem (addr r)
    · obtain ⟨head,_,inside,edge⟩ := placed.whileParts
      let a := Returning.loopTest (addr r) s
      have pc : a.pc = s.pc+3 := by simp [a,Returning.loopTest,testState_pc,pos]
      let sub := d.body s.mem h pos
      have part := sub.prefix L prog a rfl rfl (by simpa only [pc] using inside) (by omega) cells width hc hw
      rw [← d.selected s h pos] at part
      let rest := fun u => (Returning.whileLaw d.bodyCall j (Returning.loopReturn ctl s u)).map
        fun z => (2+z.1,z.2)
      have after := part.bind (b := rest) (by
        intro u hu
        have hbody : u ∈ (sub.exec.law a).support := by rwa [← d.selected s h pos]
        have ok := d.next s h pos u hu
        have uval := sub.exec.return_pc a rfl u hbody
        have uLive := sub.exec.running a rfl rfl u hbody
        have back : At prog u.2.pc [.const ctl 1,.jmpPos ctl s.pc] := by simpa only [uval,pc] using edge
        exact Continues.prepend (run_transfer prog ctl s.pc u.2 uLive back)
          (transfer_prefix prog u.2 ctl s.pc cells width uLive back (by omega) one)
          (ih (Returning.loopReturn ctl s u.2) ok.1 (by have := ok.2.1; omega) rfl
            (by simpa only [Returning.loopReturn_pc] using placed) (by simpa only [Returning.loopReturn_pc] using place)))
      have total := Continues.prepend (test_run live head) (ResourceRulesReturning.one prog s _ cells width head (show addr r < cells from (le_max_right ..).trans_lt rr)) after
      simpa only [Returning.whileLaw,ite_eq_left pos,a,rest,PMF.map_bind,PMF.map_comp,Function.comp_def,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,show 1+2=3 from rfl] using total
    · simpa only [Returning.whileLaw,ite_eq_right pos] using loop_exit_prefix placed live pos rr one

def execute (m : Memory) (h : d.inv m) (n : ℕ) (enough : (m (addr r)).toNat ≤ n) :
    Execution w (.whilePos r t) m (n*(K+3)+3) (d.final m) d.decode d.post := by
  let ret := (d.run n).strengthen (pre' := (· = m)) (fun u eqn => eqn ▸ ⟨h,enough⟩)
  refine ⟨ret,fun _ _ => le_rfl,?_,?_,?_,?_⟩
  · intro s hs; subst m; exact (d.values n s h enough).1
  · intro s hs; subst m; exact (d.values n s h enough).2
  · intro L s hs _ place z hz; subst m
    exact d.times L n s h enough (by change s.pc+((lowered t).size+5) ≤ L at place; omega) z hz
  · intro L prog s hs live placed place; subst m
    exact d.prefixes L n prog s h enough live placed (by change s.pc+((lowered t).size+5) ≤ L at place; omega)

end Iteration
end LinftySVP.Layered.Main.Impl.Prime
