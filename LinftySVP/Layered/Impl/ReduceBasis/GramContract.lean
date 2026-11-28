import LinftySVP.Layered.Impl.ReduceBasis.GramTable
import LinftySVP.Layered.Impl.ReduceBasis.ArrayFrame
import LinftySVP.Layered.Impl.ReduceBasis.BadPair
import LinftySVP.Layered.Impl.ReduceBasis.Coefficient
import LinftySVP.Layered.Impl.ReduceBasis.Parity

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Gram
open Algorithm Structured Model Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def owned (p m d : ℕ) : Finset ℕ := Finset.Icc 10 256 ∪ Finset.Ico p (limit p m d)

private theorem limitKey {p m d : ℕ} (hp : 257 < p) (k : Key m d) :
    (layout p m d hp).addr k+1 < limit p m d := by
  cases k with
  | basis r j | star r j =>
    have bound := Nat.mul_le_mul_right d (Nat.succ_le_of_lt r.isLt)
    rw [Nat.succ_mul] at bound; have := j.isLt
    simp [layout,offset,limit,baseT,baseQ,baseV,baseS,baseG]; omega
  | _ => simp [layout,offset,limit,baseT,baseQ,baseV,baseS,baseG]; omega

private theorem inside {p m d : ℕ} (hp : 257 < p) (f : ArrayKernel.Field (Key m d)) :
    (layout p m d hp).physical f ∈ owned p m d := by
  cases f with
  | port i => have := i.high; have := i.reg.isLt; simp [Layout.physical,owned]; omega
  | num k | den k =>
    have bd := limitKey hp k
    have low : p ≤ (layout p m d hp).addr k := Nat.le_add_right .. 
    simp only [Layout.physical,owned,Finset.mem_union,Finset.mem_Ico,Finset.mem_Icc]
    right; omega

/-- Caller words outside the two register/heap regions are preserved,
including the pointer bank, break and all parked caller pages. -/
theorem framed {p m d : ℕ} {hp : 257 < p} {h : Headers} {t : Text} {a b : Data m d}
    (all : ∀ bg, DataRow (layout p m d hp bg) h t a b) (w : Window) (u : Memory)
    (room : (Classical.choice (all (fun _ => none))).budget.fits w)
    (input : Represents ((layout p m d hp).store h a.grid) u) :
    ∃ v k, Steps w t u v k ∧ k ≤ (Classical.choice (all (fun _ => none))).budget.steps ∧
      SameOutside (owned p m d) u v ∧ Represents ((layout p m d hp).store h b.grid) v := by
  obtain ⟨v,k,st,bound,_,out⟩ := (Classical.choice (all (fun _ => none))).run w u room input
  let bg : Store := fun i => some (u i)
  let extra := Classical.choice (all bg)
  obtain ⟨v',j,st',_,_,out'⟩ := extra.run extra.budget.window u extra.budget.fits_window
    (background_entry (layout p m d hp) h a.grid u input)
  refine ⟨v,k,st,bound,?_,out⟩
  intro i hi; rw [uniqueMemory st st']
  apply out'
  have no : ¬∃ f, (layout p m d hp bg).physical f=i := by
    rintro ⟨f,rfl⟩; apply hi
    simpa only [Layout.physical,layout] using inside hp f
  have nt : i∉temps := by simp [temps,owned,show ctl=256 from rfl] at *; omega
  simp only [Layout.store,dite_eq_right no,finish,if_neg nt]
  rfl

def wordRat (m : Memory) (p : ℕ) : ℚ := (m p : ℚ)/(m (p+1) : ℚ)

theorem wordRat_of {m p q} (h : Rational.Pair m p q) : wordRat m p=q := by
  simp [wordRat,h.num,h.den,Rat.num_div_den]

variable {p m d : ℕ} {hp : 257 < p} {h : Headers} {t : Text} {a b : Data m d}

end LinftySVP.Layered.Main.Impl.ReduceBasis.Gram
