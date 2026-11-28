import LinftySVP.Layered.Impl.Terminal.Frame
import LinftySVP.Layered.Impl.Build.Sim

/-! Compose the physical staging/receive paths with the very certificate
provided by the child call, retaining the same external frame and envelope. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.CallSim
open Algorithm Structured Model Kit Compose

abbrev SimAt (w : Window) (L : ℕ) (t : Text) (s : State) {α : Type} (law : Comp α) (post : α → Memory → Prop) :=
  Sim ctl (w.unit L) L (w.env L) (lowered t) s law post

theorem path {w : Window} {L : ℕ} {t : Text} {m u : Memory} {ticks charge : ℕ}
    (h : Steps w t m u ticks) (s : State) (hm : s.mem = m) (live : s.halted = false)
    (paid : ticks ≤ charge) {post : Memory → Prop} (out : post u) :
    SimAt w L t s (costed charge ()) (fun _ => post) := by
  have steps := Sim.ofSteps (L := L) h s hm live paid ()
  exact steps.weaken rfl (fun _ k hk => ⟨k,hk,le_rfl⟩) (fun _ _ _ hv => hv.2.symm ▸ out)

theorem invoke {a : Input} {p : Request a .terminal} {site : Site} {w c : Window} {L : ℕ}
    {pre callee rec : Text} {s : State} {u : Memory} {k setup childFee ret : ℕ}
    {saved out : List ℤ} {input F : HProp} {post : Memory → Prop}
    (live : s.halted = false) (stage : Steps w pre s.mem u k) (paid : k ≤ setup)
    (staged : holds (Main.staged w c (input ∗ parked p w c saved) ∗ F) u)
    (child : Component callee (wrappedPort p site w c saved input out childFee) w L)
    (receive : ∀ v, holds (resumed site w c (packet c out ∗ parked p w c saved) ∗ F) v →
      ∃ z j, Steps w rec v z j ∧ j ≤ ret ∧ post z) :
    SimAt w L (.seq pre (.seq callee rec)) s (costed (setup+((enterOps+childFee+leaveOps)+ret)) ())
      (fun _ => post) := by
  have stageSim := path (L := L) stage s rfl live paid staged
  let mid : List ℤ → Memory → Prop := fun y m =>
    holds (resumed site w c (packet c y ∗ parked p w c saved) ∗ F) m
  have children (v : State) (active : v.halted = false)
      (hf : holds (Main.staged w c (input ∗ parked p w c saved) ∗ F) v.mem) :
      SimAt w L (.seq callee rec) v (costed ((enterOps+childFee+leaveOps)+ret) ()) (fun _ => post) := by
    have actual : SimAt w L callee v (costed (enterOps+childFee+leaveOps) out) mid :=
      Sim.ofRefines child.refines () v F hf active
    have full := actual.bind (f := fun _ => costed ret ()) (post₂ := fun _ => post) (by
      intro y t hy hl _ rep
      rw [costed_value] at hy
      obtain rfl := (PMF.mem_support_pure_iff ..).mp hy
      obtain ⟨z,j,rr,hj,hz⟩ := receive t.mem rep
      exact path rr t rfl hl hj hz)
    simpa only [SimAt,lowered,Named.Stmt.lower,costed,Comp.pay_pure_bind,Comp.pay_pay] using full
  have full := stageSim.bind (f := fun _ => costed ((enterOps+childFee+leaveOps)+ret) ())
    (post₂ := fun _ => post) (fun _ v _ active _ hf => children v active hf)
  simpa only [SimAt,lowered,Named.Stmt.lower,costed,Comp.pay_pure_bind,Comp.pay_pay] using full

/-- The parent's complete footprint is available also between subcalls. -/
def Owned (w : Window) : HProp := fun h => ∃ m : Memory, h = Heap.slice (footprint w) m

open private domain_slice domain_union from LinftySVP.Layered.Impl.Kit

theorem owned_domain {w h} (own : Owned w h) : HasDomain h (footprint w) := by
  obtain ⟨m,rfl⟩ := own
  exact domain_slice _ _

private theorem array_domain {p xs h} (a : IsArray p xs h) : HasDomain h (cellRange p xs.length) := by
  rw [show h = _ from a]
  exact domain_slice _ _

private theorem parked_domain {a : Input} (p : Request a .terminal) (w c : Window) (source : Memory)
    {h : Heap} (gap : Frame.spill p w < c.ptr) (hp : parked p w c (Frame.saved p w c source) h) :
    HasDomain h (Finset.Ico w.ptr c.ptr) := by
  obtain ⟨x,y,hx,⟨u,v,hu,hv,_,rfl⟩,_,rfl⟩ := hp
  have point : HasDomain v {c.ptr-1} := by rw [show v = _ from hv]; exact domain_slice _ _
  convert (domain_union (array_domain hx) (domain_union (array_domain hu) point)) using 1
  ext j
  simp only [Frame.spill,Frame.saved,readArray,List.length_ofFn,List.length_cons,cellRange,
    Finset.mem_Ico,Finset.mem_union,Finset.mem_singleton] at *
  omega

theorem resumed_domain {a : Input} {site : Site} (p : Request a .terminal) (w c : Window) (source : Memory)
    {h : Heap} {out : List ℤ} (gap : Frame.spill p w < c.ptr) (top : c.hi = w.hi) (fit : c.ptr ≤ w.hi)
    (hp : resumed site w c (packet c out ∗ parked p w c (Frame.saved p w c source)) h) :
    HasDomain h (footprint w) := by
  obtain ⟨⟨ptr,part⟩,_⟩ := hp
  obtain ⟨body,park,hd,hh,_,eq⟩ := part
  have all := domain_union (packet_domain hd) (parked_domain p w c source gap hh)
  have low : w.ptr < c.ptr := by unfold Frame.spill at gap; omega
  have dom : footprint c ∪ Finset.Ico w.ptr c.ptr = footprint w := by
    ext i; simp [footprint,top]; omega
  rw [dom,← eq] at all
  intro j
  by_cases zero : j = 0
  · subst j; simp [ptr,footprint]
  · simpa [Function.update_of_ne zero] using all j

end LinftySVP.Layered.Main.Impl.Terminal.CallSim
