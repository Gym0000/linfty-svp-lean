import LinftySVP.Layered.Impl.Grid.Component
import LinftySVP.Layered.Impl.Build.Stops

/-! Pointwise charging of the original stopping law. Uniqueness on the
complete pair of step count and physical state transfers a placed clock
estimate to the already installed certificate. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Grid.Clock
open Algorithm Structured Kit Compose
open scoped Classical

def Exits (t : Text) (s : State) (post : State → Prop) :=
  ∃ law, StopsAt ctl (lowered t) s law ∧ ∀ z ∈ law.support, post z.2

theorem observed {t : Text} {s : State} {P : State → Prop} {l : PMF (ℕ × State)}
    (stops : StopsAt ctl (lowered t) s l) (h : Exits t s P) {z} (hz : z ∈ l.support) : P z.2 := by
  obtain ⟨l',other,all⟩ := h
  exact all z (stops.unique other ▸ hz)

theorem join {a b : Text} {s : State} {P Q : State → Prop} (first : Exits a s P)
    (next : ∀ t, P t → Exits b t Q) : Exits (.seq a b) s Q := by
  obtain ⟨l,stops,pre⟩ := first
  let k (x : ℕ × State) := if h : x ∈ l.support then (next x.2 (pre x h)).choose else PMF.pure (0,x.2)
  have chosen (x : ℕ × State) (hx : x ∈ l.support) :
      StopsAt ctl (lowered b) x.2 (k x) ∧ ∀ z ∈ (k x).support, Q z.2 := by
    simp only [k,dite_eq_left hx]; exact (next x.2 (pre x hx)).choose_spec
  refine ⟨_,stops.seq k (fun x hx => (chosen x hx).1),?_⟩
  intro z hz
  obtain ⟨x,hx,rest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp rest
  exact (chosen x hx).2 y hy

theorem mono {t : Text} {s : State} {P Q : State → Prop} (h : Exits t s P)
    (le : ∀ u, P u → Q u) : Exits t s Q := by
  obtain ⟨l,stop,post⟩ := h; exact ⟨l,stop,fun z hz => le _ (post z hz)⟩

theorem retext {a b : Text} {s : State} {P : State → Prop} (eq : Link.Equiv a b) (h : Exits a s P) :
    Exits b s P := by
  obtain ⟨l,⟨k,stop⟩,post⟩ := h
  exact ⟨l,⟨k,stop.live,stop.within,fun z hz => (stop.return_pc z hz).trans (congrArg (s.pc+·) eq.size),
    stop.running,fun p fuel atPc enough => stop.correct p fuel ((eq _).symm ▸ atPc) enough⟩,post⟩

private theorem deterministic {t : Text} {s u : State} {k : ℕ} (on : s.halted=false) (live : u.halted=false)
    (pc : u.pc=s.pc+(lowered t).size) (runAt : ∀ p, At p s.pc (fragment ctl (lowered t) s.pc) → run p k s=PMF.pure u) :
    StopsAt ctl (lowered t) s (PMF.pure (k,u)) := by
  refine ⟨k,on,?_,?_,?_,?_⟩
  · intro z hz; obtain rfl := (PMF.mem_support_pure_iff ..).mp hz; exact le_rfl
  · intro z hz; obtain rfl := (PMF.mem_support_pure_iff ..).mp hz; exact pc
  · intro z hz; obtain rfl := (PMF.mem_support_pure_iff ..).mp hz; exact live
  · intro prog fuel place enough
    rw [show fuel=k+(fuel-k) from (Nat.add_sub_of_le enough).symm,run_add,runAt _ place,PMF.pure_bind,PMF.pure_bind]
    simp

structure AtReturn (s u : State) (t : Text) (m : Memory) (fee : ℕ) : Prop where
  mem : u.mem=m
  pc : u.pc=s.pc+(lowered t).size
  live : u.halted=false
  time : u.time ≤ s.time+fee

theorem steps {w : Window} {a : Text} {s : State} {u : Memory} {k L : ℕ}
    (g : Steps w a s.mem u k) (on : s.halted=false) (place : s.pc+(lowered a).size ≤ L) :
    Exits a s (fun v => AtReturn s v a u (w.unit L*k)) := by
  obtain ⟨v,hm,hp,live,go⟩ := g s rfl
  let prog := List.replicate s.pc (.halt : Instr) ++ fragment ctl (lowered a) s.pc
  have atPc : At prog s.pc (fragment ctl (lowered a) s.pc) := by simpa [prog] using (At.self prog).right
  refine ⟨_,(deterministic on (live on) hp (fun prog atPc => (go prog on atPc _ le_rfl).run)),?_⟩
  intro y hy; obtain rfl := (PMF.mem_support_pure_iff ..).mp hy; exact ⟨hm,hp,live on,(go prog on atPc L place).time⟩

theorem narrow {w : Window} {B : ℕ} {a : Text} {s : State} {u : Memory} {k L : ℕ}
    (g : Gamma.Charge.Steps w B a s.mem u k) (on : s.halted=false) (place : s.pc+(lowered a).size ≤ L) :
    Exits a s (fun v => AtReturn s v a u (Gamma.Charge.unit w B L*k)) := by
  obtain ⟨v,hm,hp,live,go⟩ := g s rfl
  let prog := List.replicate s.pc (.halt : Instr) ++ fragment ctl (lowered a) s.pc
  have atPc : At prog s.pc (fragment ctl (lowered a) s.pc) := by simpa [prog] using (At.self prog).right
  refine ⟨_,(deterministic on (live on) hp (fun prog atPc => (go prog on atPc _ le_rfl).run)),?_⟩
  intro y hy; obtain rfl := (PMF.mem_support_pure_iff ..).mp hy; exact ⟨hm,hp,live on,(go prog on atPc L place).time⟩

theorem pair {t : Text} {s : State} {P Q : State → Prop} (p : Exits t s P) (q : Exits t s Q) :
    Exits t s (fun v => P v ∧ Q v) := by
  obtain ⟨l,h,all⟩ := p
  exact ⟨l,h,fun z hz => ⟨all z hz,observed h q hz⟩⟩

end LinftySVP.Layered.Main.Impl.Grid.Clock
