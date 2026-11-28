import LinftySVP.Layered.Impl.ReduceBasis.Rational
import LinftySVP.Layered.Impl.ReduceBasis.Traversal

/-! A finite resource summary for a path through fixed array code. A path
may be specialized to mathematical indices and values. Its text is indexed
separately, so composing a data-dependent number of iterations still requires
one, fixed RAM loop body. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

structure Budget where
  steps : ℕ
  top : ℕ
  width : ℕ
deriving Inhabited

def Budget.join (a b : Budget) : Budget :=
  ⟨a.steps+b.steps, max a.top b.top, max a.width b.width⟩

def Budget.fits (a : Budget) (w : Window) := a.top ≤ w.hi ∧ a.width ≤ (w.env 0).width

theorem Budget.fits_join {a b : Budget} {w : Window} :
    (a.join b).fits w ↔ a.fits w ∧ b.fits w := by
  simp only [Budget.fits,Budget.join,max_le_iff]; tauto

/-- Words privately clobbered by each scalar program. Array headers, loop
indices and all array cells are outside this set. -/
def temps : Finset ℕ := insert ctl (Finset.Icc 10 139)

def Public (p : ℕ) := p ∉ temps

/-- Logical word store. A missing word imposes no condition on the caller's
memory. This permits uninitialized result arrays and arbitrary caller frames. -/
abbrev Store := ℕ → Option ℤ

def Represents (s : Store) (m : Memory) := ∀ i z, s i = some z → m i = z

def Put (s : Store) (i : ℕ) (z : ℤ) : Store := Function.update s i (some z)

def PublicStore (s : Store) := ∀ i ∈ temps, s i = none

theorem put_rep {s : Store} {m : Memory} {i : ℕ} {z : ℤ} (h : Represents s m) :
    Represents (Put s i z) (m.update i z) := by
  intro j x hx
  by_cases e : j=i
  · subst j; simpa [Put] using hx
  · simpa [Finsupp.update_apply,e] using h j x (by simpa [Put,e] using hx)

theorem represents_frame {s : Store} {m u : Memory} (pub : PublicStore s)
    (h : Represents s m) (fr : SameOutside temps m u) : Represents s u := by
  intro i z hz
  exact (fr i (by (intro hi; rw [pub i hi] at hz; contradiction))).trans (h i z hz)

structure Path (t : Text) (s u : Store) where
  budget : Budget
  changes : Finset ℕ
  run : ∀ w m, budget.fits w → Represents s m →
    ∃ v k, Steps w t m v k ∧ k ≤ budget.steps ∧ SameOutside (temps ∪ changes) m v ∧ Represents u v

def Path.seq {a b s u v} (f : Path a s u) (g : Path b u v) : Path (.seq a b) s v where
  budget := f.budget.join g.budget
  changes := f.changes ∪ g.changes
  run w m fit h := by
    obtain ⟨hf,hg⟩ := Budget.fits_join.mp fit
    obtain ⟨z,k,fk,fm,ff,hz⟩ := f.run w m hf h
    obtain ⟨v,j,gj,gm,gf,hv⟩ := g.run w z hg hz
    exact ⟨v,_,fk.seq gj,Nat.add_le_add fm gm,
      (ff.mono (by intro i hi; simp at hi ⊢; tauto)).trans
        (gf.mono (by intro i hi; simp at hi ⊢; tauto)),hv⟩

def Path.weaken {a s u v} (f : Path a s u) (post : ∀ i z, v i=some z → u i=some z) :
    Path a s v where
  budget := f.budget
  changes := f.changes
  run w m hw h := by
      obtain ⟨x,k,st,b,fr,hx⟩ := f.run w m hw h
      exact ⟨x,k,st,b,fr,fun i z hz => hx i z (post i z hz)⟩

def Path.skip (s : Store) : Path .skip s s where
  budget := ⟨0,0,0⟩
  changes := ∅
  run w m _ h := ⟨m,0,Steps.skip w m,le_rfl,SameOutside.refl _ _,h⟩

private theorem ctl_public_frame (m : Memory) : SameOutside temps m (m.update ctl 1) :=
  (SameOutside.refl temps m).update (by simp [temps]) 1

/-- Exact bounded unfolding of a machine while. Each witness supplies actual
guard words and the following state, including the terminal guard. -/
def Path.done {r : Fin 256} {body : Text} (s : Store) (pub : PublicStore s) (v : ℤ)
    (guard : s r.val = some v) (off : ¬0<v) : Path (.whilePos r body) s s where
  budget := ⟨3,257,bits v⟩
  changes := ∅
  run w m hw h := by
    have g := h r.val v guard
    obtain ⟨hc,hw⟩ := hw
    have top : ctl < w.hi := by change 256 < _; change 257 ≤ w.hi at hc; omega
    exact ⟨_,_,Steps.whileDone (g ▸ off) top (g ▸ hw),le_rfl,by simpa using ctl_public_frame m,
      represents_frame pub h (ctl_public_frame m)⟩

def Path.more {r : Fin 256} {body : Text} {s u z : Store} (v : ℤ) (guard : s r.val=some v)
    (on : 0<v) (pub : PublicStore u) (f : Path body s u) (g : Path (.whilePos r body) u z) :
    Path (.whilePos r body) s z where
  budget := (⟨3,257,bits v⟩ : Budget).join (f.budget.join g.budget)
  changes := f.changes ∪ g.changes
  run w m hw h := by
    obtain ⟨⟨ht,hv⟩,both⟩ := Budget.fits_join.mp hw
    obtain ⟨hf,hg⟩ := Budget.fits_join.mp both
    obtain ⟨y,k,fk,fm,ff,hy⟩ := f.run w m hf h
    have reset := ctl_public_frame y
    obtain ⟨x,j,gj,gm,gf,hx⟩ := g.run w _ hg (represents_frame pub hy reset)
    have gv := h r.val v guard
    have top : ctl < w.hi := by change 256 < _; change 257 ≤ w.hi at ht; omega
    refine ⟨_,_,Steps.whileMore (gv ▸ on) top (gv ▸ hv) fk gj,?_,?_,hx⟩
    · change _ ≤ 3+(f.budget.steps+g.budget.steps); omega
    · exact ((ff.mono (by intro i hi; simp at hi ⊢; tauto)).trans
        (reset.mono Finset.subset_union_left)).trans (gf.mono (by intro i hi; simp at hi ⊢; tauto))

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
