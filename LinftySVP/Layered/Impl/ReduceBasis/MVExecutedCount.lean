import LinftySVP.Layered.Impl.ReduceBasis.MVConditionFixedTop
import LinftySVP.Layered.Impl.ReduceBasis.MVExactSteps

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Executed
open Algorithm Structured Kit ArrayKernel

def ExistsCount (t : Text) (u : Memory) (n : ℕ) := ∃ w v, Steps w t u v n
noncomputable def count (t : Text) (u : Memory) := by
  classical
  exact if h : ∃ n, ExistsCount t u n then Classical.choose h else 0

theorem of_steps {w t u v n} (st : Steps w t u v n) : count t u=n := by
  have h : ∃ j, ExistsCount t u j := ⟨n,w,v,st⟩
  unfold count
  rw [dite_eq_left h]
  obtain ⟨w',v',old⟩ := Classical.choose_spec h
  exact unique_steps old st

theorem seq {a b u v z} (x : Physical a u v) (y : Physical b v z) :
    count (.seq a b) u=count a u+count b v := by
  obtain ⟨A,ha⟩ := x.exact_steps
  obtain ⟨B,hb⟩ := y.exact_steps
  obtain ⟨f,g⟩ := Budget.fits_join.mp (A.join B).fits_window
  have h := ha _ f
  have k := hb _ g
  rw [of_steps (h.seq k),of_steps h,of_steps k]

theorem block (os : Ops) (u : Memory) (det : ∀ o∈os, ∀ d, o.lower bank 0≠.fairBit d) :
    count (Layered.block os) u=os.length := by
  let b := SlideSteps.blockBudget os u
  exact of_steps (Steps.block os (SlideSteps.safeOfFit os u det b.window b.fits_window))

theorem atom (o : I) (u : Memory) (det : ∀ d, o.lower bank 0≠.fairBit d) :
    count (op o) u=1 := by
  let b := SlideSteps.blockBudget [o] u
  have safe := (SlideSteps.safeOfFit [o] u (by simpa using det) b.window b.fits_window).2.1
  exact of_steps (Steps.atom o det safe)

theorem yes {r : R} {x y : Text} {u v : Memory} (pos : 0<u r.val) (f : Physical x u v) :
    count (.ifPos r x y) u=1+count x u := by
  obtain ⟨b,run⟩ := f.exact_steps
  let c := Physical.control 1 (u r.val)
  obtain ⟨h,k⟩ := Budget.fits_join.mp (c.join b).fits_window
  have st := run _ k
  rw [of_steps (Steps.ifTrue (b := y) pos h.1 h.2 st),of_steps st]

theorem no {r : R} {x y : Text} {u v : Memory} (off : ¬0<u r.val) (f : Physical y u v) :
    count (.ifPos r x y) u=1+count y u+2 := by
  obtain ⟨b,run⟩ := f.exact_steps
  let c := Physical.control 3 (u r.val)
  obtain ⟨h,k⟩ := Budget.fits_join.mp (c.join b).fits_window
  have st := run _ k
  rw [of_steps (Steps.ifFalse (a := x) off h.1 h.2 st),of_steps st]

theorem whileMore {r : R} {body : Text} {u v z : Memory} (pos : 0<u r.val)
    (f : Physical body u v) (g : Physical (.whilePos r body) (v.update ctl 1) z) :
    count (.whilePos r body) u=3+count body u+count (.whilePos r body) (v.update ctl 1) := by
  obtain ⟨a,x⟩ := f.exact_steps
  obtain ⟨b,y⟩ := g.exact_steps
  let c := Physical.control 3 (u r.val)
  obtain ⟨h,fit⟩ := Budget.fits_join.mp (c.join (a.join b)).fits_window
  obtain ⟨af,bf⟩ := Budget.fits_join.mp fit
  have i := x _ af
  have j := y _ bf
  rw [of_steps (Steps.whileMore pos h.1 h.2 i j),of_steps i,of_steps j]; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Executed
