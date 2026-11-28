import LinftySVP.Layered.Impl.Prime.Branch
import LinftySVP.Layered.Impl.Merge.Sequence

/-! A known nonpositive guard still executes its full stochastic false arm,
then the two-instruction transfer. The decoder and postcondition see that
updated control word. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.RandomBranch
open Algorithm Structured Constructors Resources ResourceRulesReturning LinkedBounds Kit
open scoped Classical
open private Prime.Execution.impossible from LinftySVP.Layered.Impl.Prime.Branch
open private Kit.Steps.testSpan Kit.Steps.transferSpan from LinftySVP.Layered.Impl.Kit

variable {α : Type} {w : Window} {a b : Text} {m : Memory} {K : ℕ}
  {μ : PMF α} {read : Memory → α} {post : Memory → Prop}

def ifFalse (r : Fin 256) (off : ¬ 0 < m r.val) (bankRoom : ctl < w.hi)
    (word : bits (m r.val) ≤ (w.env 0).width) (yes : Text) (no : Prime.Execution w b m K μ read post)
    (stable : ∀ u, post u → post (u.update ctl 1)) (dec : ∀ u, post u → read (u.update ctl 1) = read u) :
    Prime.Execution w (.ifPos r yes b) m (3+K) μ read post := by
  let i := bank.address 0 r
  have ii : i = r.val := Nat.zero_add _
  let P := (· = m)
  let cy := Prime.Execution.impossible (fun x => P x ∧ 0 < x i)
    (fun _ h => off (by simpa only [show _ = m from h.1,ii] using h.2)) yes
  let cn := no.exec.strengthen (pre' := fun x => P x ∧ ¬ 0 < x i) (fun _ h => h.1)
  let ret := Returning.ifPos cy cn
  let test (s : State) := testState i (s.pc+(lowered b).size+3) s
  let target (s : State) := s.pc+(lowered b).size+3+(lowered yes).size
  have falseTest (s : State) (hs : s.mem = m) : ¬ 0 < s.mem i := hs ▸ ii ▸ off
  have law (s : State) (hs : s.mem = m) :
      ret.law s = (no.exec.law (test s)).map fun z => (3+z.1,transfer ctl (target s) z.2) := by
    simp only [ret,Returning.ifPos,ite_eq_right (falseTest s hs),cn,Returning.strengthen,test,target]
  have point (s : State) (hs : s.mem = m) : (test s).pc = s.pc+1 := by simp [test,testState_pc,falseTest s hs]
  have addr : i < w.hi := ii ▸ r.isLt.trans bankRoom
  have placed {L : ℕ} (prog : Program) (s : State) (hs : s.mem = m) (live : s.halted = false)
      (atPC : At prog s.pc (fragment ctl (lowered (.ifPos r yes b)) s.pc))
      (bound : s.pc+(lowered (.ifPos r yes b)).size ≤ L) :
      Span w L prog s (test s) 1 ∧ At prog (test s).pc (fragment ctl (lowered b) (test s).pc) ∧
      ∀ z ∈ (no.exec.law (test s)).support, Span w L prog z.2 (transfer ctl (target s) z.2) 2 := by
    change s.pc+((lowered yes).size+(lowered b).size+3) ≤ L at bound
    obtain ⟨first,inside,back,_⟩ := Returning.if_parts atPC
    refine ⟨Kit.Steps.testSpan live first (by omega) addr (hs ▸ ii ▸ word),by simpa only [point s hs] using inside,?_⟩
    intro z hz
    have pc := no.exec.return_pc (test s) hs z hz
    have running := no.exec.running (test s) hs rfl z hz
    apply Kit.Steps.transferSpan running _ (by dsimp [target]; omega) bankRoom
    simpa only [pc,point s hs,target] using back
  refine ⟨ret,?_,?_,?_,?_,?_⟩
  · intro s hs; simp only [ret,Returning.ifPos,ite_eq_right (falseTest s hs),cn,Returning.strengthen]
    exact Nat.add_le_add_left (no.bounded (test s) hs) 3
  · intro s hs z hz; rw [law s hs] at hz
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact stable _ (no.after (test s) hs v hv)
  · intro s hs; rw [law s hs,PMF.map_comp]
    apply Eq.trans _ (no.distribution (test s) hs)
    unfold PMF.map
    apply bind_congr_support
    intro v hv
    change PMF.pure (read (v.2.mem.update ctl 1)) = PMF.pure (read v.2.mem)
    exact congrArg PMF.pure (dec _ (no.after (test s) hs v hv))
  · intro L s hs live lim z hz
    rw [law s hs] at hz
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    let frag := fragment ctl (lowered (.ifPos r yes b)) s.pc
    let prog := List.replicate s.pc (.halt : Instr) ++ frag
    have atPC : At prog s.pc frag := by simpa [prog] using (At.self prog).right
    obtain ⟨head,_,endp⟩ := placed prog s hs live atPC lim
    change s.pc+((lowered yes).size+(lowered b).size+3) ≤ L at lim
    have sub := no.time L (test s) hs rfl (by rw [point s hs]; omega) v hv
    have front := head.time
    have last := (endp v hv).time
    change (transfer ctl (target s) v.2).time ≤ _
    rw [Nat.mul_add]; omega
  · intro L prog s hs live atPC lim cells width hc hw
    obtain ⟨head,inside,endp⟩ := placed prog s hs live atPC lim
    change s.pc+((lowered yes).size+(lowered b).size+3) ≤ L at lim
    have inner := no.prefix L prog (test s) hs rfl inside (by rw [point s hs]; omega) cells width hc hw
    have extend := inner.bind (b := fun u => PMF.pure (2,transfer ctl (target s) u)) (by
      intro z hz; have last := endp z hz
      exact Continues.pure last.run (last.prefix.mono hc hw))
    have all := Continues.prepend head.run (head.prefix.mono hc hw) extend
    rw [law s hs]
    simp only [PMF.pure_map] at all
    change Continues prog s (((no.exec.law (test s)).map fun x => (x.1+2,transfer ctl (target s) x.2)).map
      (fun z => (1+z.1,z.2))) cells width at all
    simpa only [PMF.map_comp,Function.comp_def,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,show (1:ℕ)+2=3 from rfl] using all

end LinftySVP.Layered.Main.Impl.Merge.RandomBranch
