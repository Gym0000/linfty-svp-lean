import LinftySVP.Layered.Impl.ReduceBasis.ArrayCells

/-! Ascending counted tabulation. Both cursor words are part of the physical
bank. A nested body can read the current index as its own length. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

structure Counter where
  length : Port
  index : Port
  left : Port
  li : length ≠ index
  lr : length ≠ left
  ir : index ≠ left

def Counter.env (c : Counter) (h : Headers) (n i : ℕ) : Headers :=
  Function.update (Function.update h c.index (some (i : ℤ))) c.left (some ((n-i : ℕ) : ℤ))

def Counter.start (c : Counter) : Ops := [.const c.index.reg 0,.sub c.left.reg c.length.reg c.index.reg]
def Counter.tick (c : Counter) : Ops :=
  [.const 130 1,.add c.index.reg c.index.reg 130,.sub c.left.reg c.length.reg c.index.reg]

def Counter.code (c : Counter) (body : Text) : Text :=
  .seq (block c.start) (.whilePos c.left.reg (.seq body (block c.tick)))

theorem Port.reg_inj {a b : Port} : a.reg.val=b.reg.val ↔ a=b := by simp [Port.reg,Fin.ext_iff]

theorem Counter.initPath {K} (l : Layout K) (c : Counter) (h : Headers) (a : Grid K) (n : ℕ)
    (len : h c.length=some (n : ℤ)) :
    Nonempty (Path (block c.start) (l.store h a) (l.store (c.env h n 0) a)) := by
  have ne : c.length.reg.val ≠ c.index.reg.val := fun e => c.li (Port.reg_inj.mp e)
  have ok : Ready c.start (l.store h a) := by
    simp [Counter.start,Ready,Access.ready,access,access.bin,after,Put,Named.Op.lower,bank,word,ne,len]
  refine ⟨(blockPath _ _ ok).weaken ?_⟩
  simp [Counter.start,outBlock,after,access,access.bin,Counter.env,l.setPort,Put,word,ne,len]

theorem Counter.tickPath {K} (l : Layout K) (c : Counter) (h : Headers) (a : Grid K) {n i : ℕ}
    (len : h c.length=some (n : ℤ)) (hi : i<n) :
    Nonempty (Path (block c.tick) (l.store (c.env h n i) a) (l.store (c.env h n (i+1)) a)) := by
  have lenI := not_congr (Port.reg_inj (a := c.length) (b := c.index)) |>.mpr c.li
  have lenL := not_congr (Port.reg_inj (a := c.length) (b := c.left)) |>.mpr c.lr
  have idxL := not_congr (Port.reg_inj (a := c.index) (b := c.left)) |>.mpr c.ir
  have low (p : Port) : p.reg.val ≠ 130 := by have := p.high; omega
  have ok : Ready c.tick (l.store (c.env h n i) a) := by
    simp [Counter.tick,Ready,Access.ready,access,access.bin,after,Put,Named.Op.lower,bank,word,low,
      Counter.env,c.li,c.lr,c.ir,lenI,lenL,idxL,len]
  refine ⟨(blockPath _ _ ok).weaken ?_⟩
  intro j z hz
  simp only [Counter.env,l.setPort] at hz
  by_cases ji : j=c.index.reg.val <;> by_cases jl : j=c.left.reg.val <;> by_cases jt : j=130
  all_goals first
    | subst j; exfalso; solve | contradiction | exact low _ (by assumption) | exact idxL (by assumption)
    | simp_all [Counter.tick,outBlock,after,access,access.bin,Put,Function.update_apply,word,
        l.publicStore h a 130 (by decide),Counter.env,c.li,c.lr,c.ir,l.setPort,ite_eq_right,Nat.cast_add,Nat.cast_one]

theorem Counter.run {K} (c : Counter) (l : Layout K) (h : Headers) (A : ℕ → Grid K)
    (n : ℕ) (body : Text) (len : h c.length=some (n : ℤ))
    (emptyI : h c.index=none) (emptyL : h c.left=none)
    (step : ∀ i : Fin n, Nonempty (Row l (c.env h n i.val) body (A i.val) (A (i.val+1)))) :
    Nonempty (Row l h (c.code body) (A 0) (A n)) := by
  let loop := Named.Stmt.whilePos c.left.reg (.seq body (block c.tick))
  have go (rem : ℕ) (j : ℕ) (eq : j+rem=n) :
      Nonempty (Path loop (l.store (c.env h n j) (A j)) (l.store (c.env h n n) (A n))) := by
    induction rem generalizing j with
    | zero =>
      have ej : j=n := by omega
      subst j; exact ⟨Path.done _ (l.publicStore _ _) 0 (by simp [Counter.env]) (by decide)⟩
    | succ rem ih =>
      have hj : j<n := by omega
      obtain ⟨a⟩ := step ⟨j,hj⟩
      obtain ⟨b⟩ := c.tickPath l h (A (j+1)) len hj
      obtain ⟨g⟩ := ih (j+1) (by omega)
      exact ⟨Path.more ((n-j : ℕ) : ℤ) (by simp [Counter.env]) (by omega) (l.publicStore _ _) (a.seq b) g⟩
  obtain ⟨f⟩ := c.initPath l h (A 0) n len
  obtain ⟨g⟩ := go n 0 (by simp)
  refine ⟨(f.seq g).weaken ?_⟩
  simp only [Counter.env,l.setPort]
  apply (Included.add (s := l.store h (A n)) (i := c.index.reg.val) (n : ℤ) (by simpa using emptyI)).trans
  apply Included.add
  have ne : c.left.reg.val ≠ c.index.reg.val := fun e => c.ir (Port.reg_inj.mp e).symm
  simp [Put,ne,emptyL]

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
