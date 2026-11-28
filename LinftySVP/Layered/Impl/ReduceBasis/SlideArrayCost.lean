import LinftySVP.Layered.Impl.ReduceBasis.SlideShortLayout

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideArrayCost
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

/-- A concrete path whose chosen step upper bound is already paid. -/
def Within (t : Text) (s u : Store) (n : ℕ) := ∃ p : Path t s u, p.budget.steps≤n

theorem Within.ofStraight {t s u n} (path : Nonempty (Path t s u)) (price : SlideStraightCost.price t=some n) :
    Within t s u n := by
  obtain ⟨p⟩ := path
  refine ⟨⟨{p.budget with steps := n},p.changes,?_⟩,le_rfl⟩
  intro w mem fit h
  obtain ⟨v,j,st,_,fr,post⟩ := p.run w mem fit h
  exact ⟨v,j,st,SlideStraightCost.steps price mem w v j st,fr,post⟩

theorem Within.seq {a b s t u n k} (f : Within a s t n) (g : Within b t u k) : Within (.seq a b) s u (n+k) := by
  obtain ⟨p,pc⟩ := f; obtain ⟨q,qc⟩ := g
  exact ⟨p.seq q,Nat.add_le_add pc qc⟩

theorem Within.weaken {t s u v n} (f : Within t s u n) (h : Included v u) : Within t s v n := by
  obtain ⟨p,c⟩ := f; exact ⟨p.weaken h,c⟩

/-- A paid path from every represented input bounds any fragment of the same text. -/
theorem Within.paid {t s u n D P Q} (f : Within t s u n) (precise : SlideSteps.Fragment t D P Q)
    (src : ∀ m, P m → Represents s m) : Paid t D P Q n := by
  obtain ⟨path,cap⟩ := f
  apply (SlideBudget.paid_iff precise _).mpr
  apply (SlideBudget.actual_le_iff precise _).mpr
  intro m pre w v j st
  obtain ⟨_,_,other,bd,_,_⟩ := path.run path.budget.window m path.budget.fits_window (src m pre)
  exact (SlideFuel.count_unique st other).le.trans (bd.trans cap)

theorem counter {K} (c : Counter) (l : ArrayKernel.Layout K) (h : Headers) (A : ℕ → Grid K)
    (n units : ℕ) (body : Text) (len : h c.length=some (n : ℤ))
    (ei : h c.index=none) (el : h c.left=none)
    (step : ∀ i : Fin n, let head := c.env h n i.val
      Within body (l.store head (A i.val)) (l.store head (A (i.val+1))) units) :
    Within (c.code body) (l.store h (A 0)) (l.store h (A n)) (5+(units+6)*n) := by
  let loop := Named.Stmt.whilePos c.left.reg (.seq body (block c.tick))
  have go (left j : ℕ) (endAt : j+left=n) :
      Within loop (l.store (c.env h n j) (A j)) (l.store (c.env h n n) (A n)) (3+(units+6)*left) := by
    induction left generalizing j with
    | zero =>
      obtain rfl : j=n := by omega
      exact ⟨Path.done _ (l.publicStore _ _) 0 (by simp [Counter.env]) (by decide),le_rfl⟩
    | succ left ih =>
      have hj : j<n := by omega
      obtain ⟨a,charge⟩ := step ⟨j,hj⟩
      obtain ⟨b,bc⟩ := Within.ofStraight (c.tickPath l h (A (j+1)) len hj) (show SlideStraightCost.price (block c.tick)=some 3 from rfl)
      obtain ⟨tail,tc⟩ := ih (j+1) (by omega)
      refine ⟨Path.more ((n-j : ℕ) : ℤ) (by simp [Counter.env]) (by omega) (l.publicStore _ _) (a.seq b) tail,?_⟩
      change 3+(a.budget.steps+b.budget.steps+tail.budget.steps) ≤ _
      rw [Nat.mul_succ]; omega
  obtain ⟨first,fc⟩ := Within.ofStraight (c.initPath l h (A 0) n len) (show SlideStraightCost.price (block c.start)=some 2 from rfl)
  obtain ⟨tail,rest⟩ := go n 0 (by simp)
  refine (Within.weaken (s := l.store h (A 0)) ⟨first.seq tail,?_⟩ ?_)
  · change first.budget.steps+tail.budget.steps≤_; omega
  · simp only [Counter.env,l.setPort]
    apply (Included.add (s := l.store h (A n)) (i := c.index.reg.val) (n : ℤ) (by simpa using ei)).trans
    apply Included.add
    have ne : c.left.reg.val≠c.index.reg.val := fun e => c.ir (Port.reg_inj.mp e).symm
    simp [Put,ne,el]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideArrayCost
