import LinftySVP.Layered.Impl.Prime.Execution

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Prime.Execution
open Algorithm Structured Constructors Resources ResourceRulesReturning LinkedBounds Kit
open scoped Classical

variable {α : Type} {w : Window} {a b : Text} {x y : Memory} {K J : ℕ}
variable {μ : PMF α} {read : Memory → α} {post : Memory → Prop}

def before (path : Steps w a x y K) (next : Execution w b y J μ read post) :
    Execution w (.seq a b) x (K+J) μ read post := by
  let first := deterministic path (fun _ => ()) (· = y) rfl () rfl
  let full := first.seq (g := fun _ => μ) (fun u (h : u = y) => by subst u; exact next)
  simpa only [PMF.pure_bind] using full

private def impossible (P : Memory → Prop) (void : ∀ m, ¬P m) (t : Text) : Returning ctl (lowered t) P where
  law s := PMF.pure (0,s)
  bound _ := 0
  within s h := False.elim (void _ h)
  return_pc s h := False.elim (void _ h)
  running s h := False.elim (void _ h)
  correct _ s _ h := False.elim (void _ h)

def ifTrue (r : Fin 256) (pos : 0 < x r.val) (bankRoom : ctl < w.hi)
    (word : bits (x r.val) ≤ (w.env 0).width) (yes : Execution w a x K μ read post) (no : Text) :
    Execution w (.ifPos r a no) x (1+K) μ read post := by
  let i := bank.address 0 r
  have ii : i = r.val := Nat.zero_add _
  let pre := (· = x)
  let cy := yes.exec.strengthen (pre' := fun m => pre m ∧ 0 < m i) (fun _ h => h.1)
  let cn := impossible (fun m => pre m ∧ ¬0 < m i)
    (fun _ h => h.2 (by change 0 < _; rw [show _ = x from h.1,ii]; exact pos)) no
  let ret := Returning.ifPos cy cn
  let start (s : State) := testState i (s.pc+(lowered no).size+3) s
  have on (s : State) (hs : s.mem = x) : 0 < s.mem i := hs ▸ ii ▸ pos
  have law (s : State) (hs : s.mem = x) :
      ret.law s = (yes.exec.law (start s)).map fun z => (1+z.1,z.2) := by
    simp only [ret,Returning.ifPos,ite_eq_left (on s hs),cy,Returning.strengthen,start]
  have pc (s : State) (hs : s.mem = x) : (start s).pc = s.pc+(lowered no).size+3 := by
    simp [start,testState_pc,on s hs]
  refine ⟨ret,?_,?_,?_,?_,?_⟩
  · intro s hs
    simp only [ret,Returning.ifPos,ite_eq_left (on s hs),cy,Returning.strengthen]
    exact Nat.add_le_add_left (yes.bounded (start s) hs) 1
  · intro s hs z hz
    rw [law s hs] at hz
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact yes.after (start s) hs v hv
  · intro s hs
    rw [law s hs,PMF.map_comp]
    exact yes.distribution (start s) hs
  · intro L s hs live place z hz
    rw [law s hs] at hz
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    change s.pc+((lowered a).size+(lowered no).size+3) ≤ L at place
    have boundPC := pc s hs
    have body := yes.time L (start s) hs rfl (by omega) v hv
    have fits : FitsPrice (addressBits (max w.hi L)) (w.env L).width s.mem (.jmpPos i (s.pc+(lowered no).size+3)) := by
      have big := Nat.lt_size_self (max w.hi L)
      have hi : i < w.hi := ii ▸ r.isLt.trans bankRoom
      have width := word.trans (width_mono w L)
      simpa [FitsPrice,pricedAddresses,operands,hs,ii] using And.intro (And.intro (show r.val < 2^(addressBits (max w.hi L)) from
          (r.isLt.trans bankRoom).trans_le (address_bound w.hi L))
          (show s.pc+(lowered no).size+3 < 2^(addressBits (max w.hi L)) by change _ < 2^(max w.hi L).size; omega)) width
    have first : (start s).time ≤ s.time+w.unit L := Nat.add_le_add_left (cost_le_price fits) _
    rw [Nat.mul_add,Nat.mul_one]; dsimp only; omega
  · intro L prog s hs live placed place cells width hc hw
    change s.pc+((lowered a).size+(lowered no).size+3) ≤ L at place
    obtain ⟨test,_,_,branch⟩ := Returning.if_parts placed
    have posPC := pc s hs
    have after := yes.prefix L prog (start s) hs rfl (by simpa only [posPC] using branch)
      (by omega) cells width hc hw
    rw [law s hs]
    exact Continues.prepend (test_run live test)
      (one prog s _ cells width test (show i < cells from ii ▸ (r.isLt.trans bankRoom).trans_le hc)) after

end LinftySVP.Layered.Main.Impl.Prime.Execution
