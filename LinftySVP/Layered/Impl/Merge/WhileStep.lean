import LinftySVP.Layered.Impl.Prime.Execution
import LinftySVP.Layered.Impl.Merge.RandomBranch

/-! Positive iteration with a continuation chosen from the actual body
return. The source is still a single compiled while. The logical recursion
can count remaining occurrence IDs even though physical register 4 is a flag. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.WhileStep
open Algorithm Structured Constructors Resources ResourceRulesReturning LinkedBounds Kit
open scoped Classical

structure Iteration (α β : Type) (w : Window) (r : Fin 256) (b : Text) (m : Memory) (K J : ℕ) where
  read : Memory → α
  mid : Memory → Prop
  model : PMF α
  rest : α → PMF β
  decode : Memory → β
  post : Memory → Prop
  on : 0 < m r.val
  room : ctl < w.hi
  word : bits (m r.val) ≤ (w.env 0).width
  front : Prime.Execution w b m K model read mid
  next : ∀ v, mid v → Prime.Execution w (.whilePos r b) (v.update ctl 1) J (rest (read v)) decode post

namespace Iteration
variable {α β : Type} {w r b m K J} (D : Iteration α β w r b m K J)
abbrev addr (r : Fin 256) := bank.address 0 r

private def suffix (s : State) (x : ℕ × State) :=
  if h : D.mid x.2.mem then (D.next x.2.mem h).exec.law (Returning.loopReturn ctl s x.2)
  else PMF.pure (0,x.2)

def law (s : State) : PMF (ℕ × State) :=
  (D.front.exec.law (Returning.loopTest (addr r) s)).bind fun x =>
    (D.suffix s x).map fun y => (x.1+3+y.1,y.2)

private theorem more (s : State) (hs : s.mem = m) {x} (hx : x ∈ (D.front.exec.law (Returning.loopTest (addr r) s)).support) :
    D.mid x.2.mem := D.front.after (Returning.loopTest (addr r) s) hs _ hx

theorem members {s : State} (hs : s.mem = m) {z} (hz : z ∈ (D.law s).support) :
    ∃ x ∈ (D.front.exec.law (Returning.loopTest (addr r) s)).support,
      ∃ h : D.mid x.2.mem, ∃ y ∈ ((D.next _ h).exec.law (Returning.loopReturn ctl s x.2)).support,
        z = (x.1+3+y.1,y.2) := by
  obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
  obtain ⟨y,hy,eq⟩ := (PMF.mem_support_map_iff ..).mp hz
  have ok := D.more s hs hx
  exact ⟨x,hx,ok,y,by simpa only [suffix,dite_eq_left ok] using hy,eq.symm⟩

include D in
private theorem pc (s : State) (hs : s.mem = m) :
    (Returning.loopTest (addr r) s).pc = s.pc+3 := by
  have on : 0 < s.mem (addr r) := by rw [hs,show addr r = r.val from Nat.zero_add _]; exact D.on
  simp [Returning.loopTest,testState_pc,on]

private theorem correct (P : Program) (s : State) (fuel : ℕ) (hs : s.mem = m) (live : s.halted = false)
    (placed : At P s.pc (fragment ctl (.whilePos (addr r) (lowered b)) s.pc)) (enough : K+3+J ≤ fuel) :
    run P fuel s = (D.law s).bind fun z => run P (fuel-z.1) z.2 := by
  obtain ⟨head,_,inside,back⟩ := placed.whileParts
  let t := Returning.loopTest (addr r) s
  have pos : 0 < s.mem (addr r) := by rw [hs,show addr r = r.val from Nat.zero_add _]; exact D.on
  have begin : run P 1 s = PMF.pure t := test_run live head
  have bx := D.front.bounded t hs
  have tp := D.pc s hs
  conv_lhs => rw [show fuel = 1+(fuel-1) by omega,run_add,begin,PMF.pure_bind]
  rw [D.front.exec.correct P t (fuel-1) hs rfl (by simpa only [t,tp] using inside) (by omega)]
  simp only [law,PMF.bind_bind,PMF.bind_map]
  apply bind_congr_support
  intro x hx
  have f := D.front.exec.within t hs x hx
  have ok := D.more s hs hx
  have xp := D.front.exec.return_pc t hs x hx
  have xr := D.front.exec.running t hs rfl x hx
  let u := Returning.loopReturn ctl s x.2
  have sub := (D.next _ ok).bounded u rfl
  rw [show fuel-1-x.1 = 2+(fuel-(x.1+3)) by omega,run_add,
    run_transfer P ctl s.pc x.2 xr (by simpa only [xp,t,tp] using back),PMF.pure_bind]
  change run P (fuel-(x.1+3)) u = _
  have installed : At P u.pc (fragment ctl (lowered (.whilePos r b)) u.pc) := by
    change At P u.pc (fragment ctl (.whilePos (addr r) (lowered b)) u.pc)
    simpa only [u,Returning.loopReturn_pc] using placed
  rw [(D.next _ ok).exec.correct P u (fuel-(x.1+3)) rfl rfl installed (by omega)]
  simp only [suffix,dite_eq_left ok]
  congr 1
  funext y; simp only [Function.comp_def]; rw [Nat.sub_sub]

def returning : Returning ctl (lowered (.whilePos r b)) (· = m) where
  law := D.law
  bound _ := K+3+J
  within s hs z hz := by
    obtain ⟨x,hx,ok,y,hy,rfl⟩ := D.members hs hz
    have i := (D.front.exec.within (Returning.loopTest (addr r) s) hs x hx).trans (D.front.bounded (Returning.loopTest (addr r) s) hs)
    have j := ((D.next _ ok).exec.within (Returning.loopReturn ctl s x.2) rfl y hy).trans ((D.next _ ok).bounded (Returning.loopReturn ctl s x.2) rfl)
    dsimp only; omega
  return_pc s hs z hz := by
    obtain ⟨x,_,ok,y,hy,rfl⟩ := D.members hs hz
    simpa only [Returning.loopReturn_pc] using (D.next _ ok).exec.return_pc (Returning.loopReturn ctl s x.2) rfl y hy
  running s hs _ z hz := by
    obtain ⟨x,_,ok,y,hy,rfl⟩ := D.members hs hz
    exact (D.next _ ok).exec.running (Returning.loopReturn ctl s x.2) rfl rfl y hy
  correct := D.correct

open private Kit.Steps.testSpan Kit.Steps.transferSpan from LinftySVP.Layered.Impl.Kit

private theorem spans {L : ℕ} (prog : Program) (s : State) (hs : s.mem = m) (on : s.halted = false)
    (placed : At prog s.pc (fragment ctl (lowered (.whilePos r b)) s.pc))
    (limit : s.pc+(lowered (.whilePos r b)).size ≤ L) :
    let t := Returning.loopTest (addr r) s
    Span w L prog s t 1 ∧ At prog t.pc (fragment ctl (lowered b) t.pc) ∧
      ∀ x ∈ (D.front.exec.law t).support, Span w L prog x.2 (Returning.loopReturn ctl s x.2) 2 := by
  change s.pc+((lowered b).size+5) ≤ L at limit
  obtain ⟨head,_,inside,back⟩ := placed.whileParts
  have ii : addr r = r.val := Nat.zero_add _
  have tp := D.pc s hs
  refine ⟨Kit.Steps.testSpan on head (by omega) (ii ▸ r.isLt.trans D.room) (hs ▸ ii ▸ D.word),
    by simpa only [tp] using inside,?_⟩
  intro x hx
  have xp := D.front.exec.return_pc (Returning.loopTest (addr r) s) hs x hx
  have xr := D.front.exec.running (Returning.loopTest (addr r) s) hs rfl x hx
  exact Kit.Steps.transferSpan xr (by simpa only [xp,tp] using back) (by omega) D.room

/-- The cost spent through the real back edge, before the chosen continuation. -/
theorem to_back {L : ℕ} (s : State) (hs : s.mem = m) (on : s.halted = false)
    (limit : s.pc+(lowered (.whilePos r b)).size ≤ L) (x)
    (hx : x ∈ (D.front.exec.law (Returning.loopTest (addr r) s)).support) :
    (Returning.loopReturn ctl s x.2).time ≤ s.time+w.unit L*(K+3) := by
  let frag := fragment ctl (lowered (.whilePos r b)) s.pc
  let prog := List.replicate s.pc (.halt:Instr) ++ frag
  obtain ⟨head,_,edge⟩ := D.spans prog s hs on (by simpa [prog] using (At.self prog).right) limit
  have t := D.front.time L (Returning.loopTest (addr r) s) hs rfl (by
    rw [D.pc s hs]; change s.pc+((lowered b).size+5) ≤ L at limit; omega) x hx
  have a := head.time
  have b := (edge x hx).time
  rw [Nat.mul_add]; omega

def execution : Prime.Execution w (.whilePos r b) m (K+3+J) (D.model.bind D.rest) D.decode D.post := by
  refine ⟨D.returning,fun _ _ => le_rfl,?_,?_,?_,?_⟩
  · intro s hs z hz
    obtain ⟨x,_,ok,y,hy,rfl⟩ := D.members hs hz
    exact (D.next _ ok).after (Returning.loopReturn ctl s x.2) rfl y hy
  · intro s hs
    change (D.law s).map _ = _
    rw [law,PMF.map_bind]
    apply Eq.trans _ (congrArg (fun law => PMF.bind law D.rest) (D.front.distribution (Returning.loopTest (addr r) s) hs))
    rw [PMF.bind_map]
    apply bind_congr_support
    intro x hx
    have ok := D.more s hs hx
    simpa only [suffix,dite_eq_left ok,PMF.map_comp,Function.comp_def] using
      (D.next _ ok).distribution (Returning.loopReturn ctl s x.2) rfl
  · intro L s hs on lim z hz
    obtain ⟨x,hx,ok,y,hy,rfl⟩ := D.members hs hz
    have front := D.to_back s hs on lim x hx
    have tail := (D.next _ ok).time L (Returning.loopReturn ctl s x.2) rfl rfl (by simpa only [Returning.loopReturn_pc] using lim) y hy
    rw [Nat.mul_add]; dsimp only; omega
  · intro L prog s hs on placed lim cells width hc hw
    obtain ⟨head,inside,edges⟩ := D.spans prog s hs on placed lim
    let t := Returning.loopTest (addr r) s
    have front := D.front.prefix L prog t hs rfl inside (by
      dsimp [t]; rw [D.pc s hs]; change s.pc+((lowered b).size+5) ≤ L at lim; omega) cells width hc hw
    let tail (v : State) := (D.suffix s (0,v)).map fun y => (2+y.1,y.2)
    have past := front.bind (b := tail) (by
      intro x hx; have ok := D.more s hs hx
      have part := (D.next _ ok).prefix L prog (Returning.loopReturn ctl s x.2) rfl rfl
        (by simpa only [Returning.loopReturn_pc] using placed) (by simpa only [Returning.loopReturn_pc] using lim) cells width hc hw
      have edge := edges x hx
      simpa only [tail,suffix,dite_eq_left ok] using Continues.prepend edge.run (edge.prefix.mono hc hw) part)
    have all := Continues.prepend head.run (head.prefix.mono hc hw) past
    change Continues prog s (D.law s) cells width
    simpa only [law,t,tail,suffix,PMF.map_bind,PMF.map_comp,Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
      show (1:ℕ)+2=3 from rfl] using all

end Iteration
end LinftySVP.Layered.Main.Impl.Merge.WhileStep
