import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLPathCost

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVolume
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideArrayCost
open LLL

private theorem counterHeaders {K} (c : Counter) (l : Layout K) (h : ℕ → Headers)
    (a : ℕ → Grid K) (n units : ℕ) (body : Text) (len : ∀ i≤n, h i c.length=some (n:ℤ))
    (emptyI : h n c.index=none) (emptyL : h n c.left=none)
    (step : ∀ i : Fin n, Within body (l.store (c.env (h i) n i) (a i))
      (l.store (c.env (h (i.val+1)) n i) (a (i.val+1))) units) :
    Within (c.code body) (l.store (h 0) (a 0)) (l.store (h n) (a n)) (5+(units+6)*n) := by
  let s (i : ℕ) := l.store (c.env (h i) n i) (a i)
  let loop := Named.Stmt.whilePos c.left.reg (.seq body (block c.tick))
  have go (k j : ℕ) (eq : j+k=n) : Within loop (s j) (s n) (3+(units+6)*k) := by
    induction k generalizing j with
    | zero =>
      obtain rfl : j=n := by omega
      exact ⟨Path.done _ (l.publicStore _ _) 0 (by simp [s,Counter.env]) (by decide),le_rfl⟩
    | succ k ih =>
      have hj : j<n := by omega
      obtain ⟨f,cf⟩ := step ⟨j,hj⟩
      obtain ⟨g,cg⟩ := Within.ofStraight (c.tickPath l (h (j+1)) (a (j+1)) (len _ (by omega)) hj)
        (show SlideStraightCost.price (block c.tick)=some 3 from rfl)
      obtain ⟨tail,ct⟩ := ih (j+1) (by omega)
      refine ⟨Path.more ((n-j : ℕ):ℤ) (by simp [s,Counter.env]) (by omega) (l.publicStore _ _) (f.seq g) tail,?_⟩
      change 3+(f.budget.steps+g.budget.steps+tail.budget.steps)≤_
      rw [Nat.mul_succ]; omega
  obtain ⟨init,ci⟩ := Within.ofStraight (c.initPath l (h 0) (a 0) n (len _ (Nat.zero_le _)))
    (show SlideStraightCost.price (block c.start)=some 2 from rfl)
  obtain ⟨rest,cr⟩ := go n 0 (by simp)
  refine (Within.weaken ⟨init.seq rest,?_⟩ ?_)
  · change init.budget.steps+rest.budget.steps≤_; omega
  · simp only [s,Counter.env,l.setPort]
    apply (Included.add (s := l.store (h n) (a n)) (i := c.index.reg.val) (n:ℤ) (by simpa using emptyI)).trans
    apply Included.add
    have ne : c.left.reg.val≠c.index.reg.val := fun e => c.ir (Port.reg_inj.mp e).symm
    simp [Put,ne,emptyL]

private theorem accPaid {K} (c : Counter) (l : Layout K) (a : Grid K) (h : Headers) (p : Port) (n units : ℕ)
    (val : ℕ → ℤ) (code : Text) (len : h c.length=some (n : ℤ))
    (ix : p≠c.index) (lf : p≠c.left) (length : c.length≠p)
    (empty : Gram.Free c h) (init : h p=some (val 0))
    (step : ∀ i : Fin n, let cur := c.env (Function.update h p (some (val i.val))) n i.val
      Within code (l.store cur a) (l.store (Function.update cur p (some (val (i.val+1)))) a) units) :
    Within (c.code code) (l.store h a) (l.store (Function.update h p (some (val n))) a) (5+(units+6)*n) := by
  let atN (j : ℕ) := Function.update h p (some (val j))
  have zero : atN 0=h := by funext j; by_cases e : j=p <;> simp_all [atN]
  have f := counterHeaders c l atN (fun _ => a) n units code (by intro j _; simp [atN,length,len])
    (by simpa [atN,Ne.symm ix] using empty.1) (by simpa [atN,Ne.symm lf] using empty.2)
  rw [← zero]
  suffices tail : Within (c.code code) (l.store (atN 0) a) (l.store (atN n) a) (5+(units+6)*n) from by simpa [atN,Function.update_idem] using tail
  apply f
  intro i
  have ineq := cursor_update c h p i.val n (val i.val) ix lf
  have outeq := cursor_update c h p i.val n (val (i.val+1)) ix lf
  simpa only [atN,ineq,outeq,Function.update_idem] using step i

def denSteps (m d : ℕ) := 1+(5+((5+(9+6)*d)+6)*m)

private theorem denInnerPaid {p m d h} (hp : 257 < p) (bg : Store) (s : Gram.Static p m d h)
    (a : Gram.Data m d) (i : Fin m) (row : h 20=some (i.val : ℤ))
    (free : Gram.Free Gram.cols h) (x : ℤ) (xv : h 31=some x) :
    let l := Gram.layout p m d hp bg
    Within (Gram.cols.code denCell) (l.store h a.grid)
      (l.store (Function.update h 31 (some (x*∏ j, ((a.basis i j).den : ℤ)))) a.grid) (5+(9+6)*d) := by
  intro l
  let entry (j : Fin d) := ((a.basis i j).den : ℤ)
  let val (k : ℕ) := x*prefProduct entry k
  have loop := accPaid Gram.cols l a.grid h 31 d 9 val denCell s.rank (by decide) (by decide) (by decide) free
    (by simpa [val] using xv)
  apply (by simpa [entry,val] using loop : _ → _)
  intro j
  let hh := Function.update h (31 : Port) (some (val j.val))
  let cur := Gram.cols.env hh d j.val
  have sh := (updatedStatic s 31 (by decide) (val j.val)).counter Gram.cols (by decide) (by decide) d j.val
  have ri : cur 20=some (i.val : ℤ) := by simp [cur,hh,Gram.cols,Counter.env,row]
  have cj : cur 16=some (j.val : ℤ) := by simp [cur,Gram.cols,Counter.env]
  have acc : cur 31=some (val j.val) := by simp [cur,hh,Gram.cols,Counter.env]
  let step := multiplyPath (l := l) (a := a.grid) (sh.basisAt ri cj) true 31 _ (a.basis i j) acc rfl
  simpa only [denCell,val,prod_step,mul_assoc,entry,ite_true] using Within.ofStraight step (show SlideStraightCost.price denCell=some 9 from rfl)

theorem denominatorPaid {p m d h} (hp : 257 < p) (bg : Store) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (fr : Gram.Free Gram.rows h) (fc : Gram.Free Gram.cols h) :
    let l := Gram.layout p m d hp bg
    Within denCode (l.store h a.grid)
      (l.store (Function.update h 31 (some (denominator a.basis : ℤ))) a.grid) (denSteps m d) := by
  intro l
  let one := Function.update h (31 : Port) (some (1 : ℤ))
  have raw := arithPath l a.grid [.lit 31 1] h (by simp [defined,Arith.ready])
  have init := Within.ofStraight raw (show SlideStraightCost.price (ArrayKernel.arithmetic [.lit 31 1])=some 1 from rfl)
  let term (i : Fin m) := ∏ j, ((a.basis i j).den : ℤ)
  let val := prefProduct term
  have rowN : one 0=some (m : ℤ) := by simp [one,s.n]
  have f := accPaid Gram.rows l a.grid one 31 m (5+(9+6)*d) val (Gram.cols.code denCell) rowN (by decide) (by decide)
    (by decide) (by simpa [one,Gram.Free,Gram.rows] using fr) (by simp [one,val])
  have each (i : Fin m) :
      let cur := Gram.rows.env (Function.update one (31 : Port) (some (val i.val))) m i.val
      Within (Gram.cols.code denCell) (l.store cur a.grid)
        (l.store (Function.update cur 31 (some (val (i.val+1)))) a.grid) (5+(9+6)*d) := by
    intro cur
    have stat := (updatedStatic (updatedStatic s 31 (by decide) 1) 31 (by decide) (val i.val)).counter
      Gram.rows (by decide) (by decide) m i.val
    have ri : cur 20=some (i.val : ℤ) := by simp [cur,Counter.env,Gram.rows]
    have ci : Gram.Free Gram.cols cur := by
      simpa [cur,Gram.cols,Gram.rows,Gram.Free,Counter.env,one] using fc
    have acc : cur 31=some (val i.val) := by simp [cur,Gram.rows,Counter.env]
    simpa only [val,prod_step,term] using denInnerPaid hp bg stat a i ri ci (val i.val) acc
  have e : val m=(denominator a.basis : ℤ) := by simp [val,term,denominator]
  apply init.seq
  simpa [denRows,one,e,Function.update_idem,result,Arith.update,Arith.dst,Arith.val] using f each

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVolume
