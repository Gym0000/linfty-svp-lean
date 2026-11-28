import LinftySVP.Layered.Impl.ReduceBasis.TopFillRegisters

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillArray
open Algorithm Structured Kit ArrayKernel C5 Kern LLL

theorem counterHeadersB {T X K} (c : Counter) (l : Layout K) (h : ℕ → Headers)
    (a : ℕ → Grid K) (n units : ℕ) (body : Text) (len : ∀ i≤n, h i c.length=some (n:ℤ))
    (emptyI : h n c.index=none) (emptyL : h n c.left=none)
    (hT : 257≤T) (nT : n≤T) (hX : T.size≤X)
    (step : ∀ i : Fin n, BPath T X body (l.store (c.env (h i) n i) (a i))
      (l.store (c.env (h (i.val+1)) n i) (a (i.val+1))) units) :
    BPath T X (c.code body) (l.store (h 0) (a 0)) (l.store (h n) (a n)) (5+(units+6)*n) := by
  let s (i : ℕ) := l.store (c.env (h i) n i) (a i)
  let loop := Named.Stmt.whilePos c.left.reg (.seq body (block c.tick))
  have go (k j : ℕ) (eq : j+k=n) : BPath T X loop (s j) (s n) (3+(units+6)*k) := by
    induction k generalizing j with
    | zero =>
      obtain rfl : j=n := by omega
      exact BPath.done _ (l.publicStore _ _) 0 (by simp [s,Counter.env]) (by decide) hT (by simp [FasterSVP.RAM.bits])
    | succ k ih =>
      have hj : j<n := by omega
      have f := step ⟨j,hj⟩
      have g := counterTickB l c (h (j+1)) (a (j+1)) (len _ (by omega)) hj hT nT hX
      have tail := ih (j+1) (by omega)
      exact (BPath.more ((n-j:ℕ):ℤ) (by simp [s,Counter.env]) (by omega) (l.publicStore _ _)
        (f.seq g) tail hT (bits_le (by omega) (by omega) hX)).mono (by rw [Nat.mul_succ]; omega)
  have init := counterInitB l c (h 0) (a 0) n (len _ (Nat.zero_le _)) hT nT hX
  have rest := go n 0 (by simp)
  refine (init.seq rest).weaken ?_ |>.mono (by omega)
  simp only [s,Counter.env,l.setPort]
  apply (Included.add (s := l.store (h n) (a n)) (i := c.index.reg.val) (n:ℤ) (by simpa using emptyI)).trans
  apply Included.add
  have ne : c.left.reg.val≠c.index.reg.val := fun e => c.ir (Port.reg_inj.mp e).symm
  simp [Put,ne,emptyL]

theorem accB {T X K} (c : Counter) (l : Layout K) (a : Grid K) (h : Headers) (p : Port) (n units : ℕ)
    (val : ℕ → ℤ) (code : Text) (len : h c.length=some (n : ℤ))
    (ix : p≠c.index) (lf : p≠c.left) (length : c.length≠p)
    (empty : Gram.Free c h) (init : h p=some (val 0))
    (hT : 257≤T) (nT : n≤T) (hX : T.size≤X)
    (step : ∀ i : Fin n, let cur := c.env (Function.update h p (some (val i.val))) n i.val
      BPath T X code (l.store cur a) (l.store (Function.update cur p (some (val (i.val+1)))) a) units) :
    BPath T X (c.code code) (l.store h a) (l.store (Function.update h p (some (val n))) a) (5+(units+6)*n) := by
  let atN (j : ℕ) := Function.update h p (some (val j))
  have zero : atN 0=h := by funext j; by_cases e : j=p <;> simp_all [atN]
  have f := counterHeadersB c l atN (fun _ => a) n units code (by intro j _; simp [atN,length,len])
    (by simpa [atN,Ne.symm ix] using empty.1) (by simpa [atN,Ne.symm lf] using empty.2) hT nT hX
  rw [← zero]
  suffices tail : BPath T X (c.code code) (l.store (atN 0) a) (l.store (atN n) a) (5+(units+6)*n) from by simpa [atN,Function.update_idem] using tail
  apply f
  intro i
  have ineq := cursor_update c h p i.val n (val i.val) ix lf
  have outeq := cursor_update c h p i.val n (val (i.val+1)) ix lf
  simpa only [atN,ineq,outeq,Function.update_idem] using step i

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillArray
