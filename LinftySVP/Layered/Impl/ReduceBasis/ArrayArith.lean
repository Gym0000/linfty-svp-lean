import LinftySVP.Layered.Impl.ReduceBasis.ArrayFor

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

/-- Integer arithmetic in the persistent header bank. -/
inductive Arith
  | lit (dst : Port) (z : ℤ)
  | add (dst x y : Port) | sub (dst x y : Port) | mul (dst x y : Port)
  | div (dst x y : Port)

def Arith.op : Arith → Named.Op Reg
  | .lit d z => .const d.reg z
  | .add d x y => .add d.reg x.reg y.reg
  | .sub d x y => .sub d.reg x.reg y.reg
  | .mul d x y => .mul d.reg x.reg y.reg
  | .div d x y => .ediv d.reg x.reg y.reg

def Arith.dst : Arith → Port
  | .lit d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .div d _ _ => d

def Arith.val (h : Headers) : Arith → ℤ
  | .lit _ z => z
  | .add _ x y => (h x).getD 0+(h y).getD 0
  | .sub _ x y => (h x).getD 0-(h y).getD 0
  | .mul _ x y => (h x).getD 0*(h y).getD 0
  | .div _ x y => (h x).getD 0/(h y).getD 0

def Arith.ready (h : Headers) : Arith → Prop
  | .lit _ _ => True
  | .add _ x y | .sub _ x y | .mul _ x y | .div _ x y => (h x).isSome ∧ (h y).isSome

def Arith.update (o : Arith) (h : Headers) := Function.update h o.dst (some (o.val h))
def arithmetic (ops : List Arith) := block (ops.map Arith.op)
def result : List Arith → Headers → Headers
  | [],h => h | o::os,h => result os (o.update h)
def defined : List Arith → Headers → Prop
  | [],_ => True | o::os,h => o.ready h ∧ defined os (o.update h)

theorem arithPath {K} (l : Layout K) (a : Grid K) (ops : List Arith) (h : Headers) (ok : defined ops h) :
    Nonempty (Path (arithmetic ops) (l.store h a) (l.store (result ops h) a)) := by
  induction ops generalizing h with
  | nil => exact ⟨Path.skip _⟩
  | cons o os ih =>
    have read : (access (l.store h a) o.op).ready (l.store h a) := by
      have ready := ok.1
      cases o <;> simp_all [Arith.ready,Arith.op,Access.ready,access,access.bin,word,Option.isSome_iff_exists]
      all_goals obtain ⟨⟨v,hv⟩,⟨z,hz⟩⟩ := ready; simp [hv,hz]
    have det : ∀ d, o.op.lower bank 0≠.fairBit d := by cases o <;> simp [Arith.op,Named.Op.lower]
    let fst := atom (l.store h a) o.op det read
    have transfer : after (l.store h a) o.op=l.store (o.update h) a := by
      rw [Arith.update,l.setPort]; cases o <;> simp [Arith.op,Arith.dst,Arith.val,after,access,access.bin,word]
    exact ⟨(transfer ▸ fst).seq (Classical.choice (ih _ ok.2))⟩

theorem Counter.runHeaders {K} (c : Counter) (l : Layout K) (h : ℕ → Headers)
    (a : ℕ → Grid K) (n : ℕ) (body : Text) (len : ∀ i≤n, h i c.length=some (n : ℤ))
    (emptyI : h n c.index=none) (emptyL : h n c.left=none)
    (step : ∀ i : Fin n, Nonempty (Path body (l.store (c.env (h i) n i) (a i))
      (l.store (c.env (h (i.val+1)) n i) (a (i.val+1))))) :
    Nonempty (Path (c.code body) (l.store (h 0) (a 0)) (l.store (h n) (a n))) := by
  let s (i : ℕ) := l.store (c.env (h i) n i) (a i)
  let loop := Named.Stmt.whilePos c.left.reg (.seq body (block c.tick))
  have go (k j : ℕ) (eq : j+k=n) : Nonempty (Path loop (s j) (s n)) := by
    induction k generalizing j with
    | zero =>
      have ej : j=n := by omega
      subst j
      exact ⟨Path.done _ (l.publicStore _ _) 0 (by simp [s,Counter.env]) (by decide)⟩
    | succ k ih =>
      have hj : j<n := by omega
      obtain ⟨f⟩ := step ⟨j,hj⟩
      obtain ⟨g⟩ := c.tickPath l (h (j+1)) (a (j+1)) (len _ (by omega)) hj
      obtain ⟨tail⟩ := ih (j+1) (by omega)
      exact ⟨Path.more ((n-j : ℕ) : ℤ) (by simp [s,Counter.env]) (by omega) (l.publicStore _ _) (f.seq g) tail⟩
  obtain ⟨init⟩ := c.initPath l (h 0) (a 0) n (len _ (Nat.zero_le _))
  obtain ⟨rest⟩ := go n 0 (by simp)
  refine ⟨(init.seq rest).weaken ?_⟩
  simp only [s,Counter.env,l.setPort]
  apply (Included.add (s := l.store (h n) (a n)) (i := c.index.reg.val) (n : ℤ) (by simpa using emptyI)).trans
  apply Included.add
  have ne : c.left.reg.val≠c.index.reg.val := fun e => c.ir (Port.reg_inj.mp e).symm
  simp [Put,ne,emptyL]

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
