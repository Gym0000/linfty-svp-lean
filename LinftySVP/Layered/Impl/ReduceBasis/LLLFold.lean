import LinftySVP.Layered.Impl.ReduceBasis.ArrayRegister
import LinftySVP.Layered.Impl.ReduceBasis.GramBindings

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel

def range (n k : ℕ) := Finset.univ.filter (fun i : Fin n => i.val<k)
@[simp] theorem range_zero (n : ℕ) : range n 0=∅ := by ext i; simp [range]
@[simp] theorem range_full (n : ℕ) : range n n=Finset.univ := by ext i; simp [range,i.isLt]
theorem range_succ {n} (j : Fin n) : range n (j.val+1)=insert j (range n j.val) := by
  ext i
  simp only [range,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
  constructor
  · intro h; by_cases eq : i.val=j.val
    · exact Or.inl (Fin.ext eq)
    · exact Or.inr (by omega)
  · rintro (rfl|h) <;> omega

def prefProduct {n} (f : Fin n → ℤ) (k : ℕ) := ∏ i ∈ range n k, f i
@[simp] theorem prod_zero {n} (f : Fin n → ℤ) : prefProduct f 0=1 := by simp [prefProduct]
@[simp] theorem prod_full {n} (f : Fin n → ℤ) : prefProduct f n=∏ i, f i := by simp [prefProduct]
theorem prod_step {n} (f : Fin n → ℤ) (j : Fin n) : prefProduct f (j.val+1)=prefProduct f j.val*f j := by
  simp [prefProduct,range_succ,show j∉range n j.val by simp [range],mul_comm]

theorem updatedStatic {p m d h} (s : Gram.Static p m d h) (slot : Port) (gt : 10 < slot.val) (z : ℤ) :
    Gram.Static p m d (Function.update h slot (some z)) := by
  have keep (i : Port) (hi : i.val≤10) : Function.update h slot (some z) i=h i := by
    have ne : i≠slot := fun e => by subst i; omega
    simp [ne]
  exact ⟨(keep 0 (by decide)).trans s.n,(keep 1 (by decide)).trans s.rank,(keep 2 (by decide)).trans s.stride,
    (keep 3 (by decide)).trans s.zero,(keep 4 (by decide)).trans s.basis,(keep 5 (by decide)).trans s.star,
    (keep 6 (by decide)).trans s.square,(keep 7 (by decide)).trans s.vec,(keep 8 (by decide)).trans s.q,
    (keep 9 (by decide)).trans s.t,(keep 10 (by decide)).trans s.two⟩

theorem cursor_update (c : Counter) (h : Headers) (p : Port) (i n : ℕ) (z : ℤ)
    (ix : p≠c.index) (lf : p≠c.left) :
    c.env (Function.update h p (some z)) n i=Function.update (c.env h n i) p (some z) := by
  funext j; by_cases eq : j=p
  · subst j; simp [Counter.env,ix,lf]
  · by_cases a : j=c.index <;> by_cases b : j=c.left <;> simp_all [Counter.env,Function.update_apply]

def multiplyField (e : Entry) (den : Bool) (acc : Port) : Text :=
  .seq (block (loadPair e 10 11)) (block [.mul acc.reg acc.reg (if den then 11 else 10)])

theorem multiplyPath {K} {l : Layout K} {h : Headers} {a : Grid K} {e k}
    (v : AtCell l h e k) (den : Bool) (acc : Port) (x : ℤ) (q : ℚ)
    (hx : h acc=some x) (hq : a k=some q) :
    let y := if den then (q.den : ℤ) else q.num
    Nonempty (Path (multiplyField e den acc) (l.store h a) (l.store (Function.update h acc (some (x*y))) a)) := by
  intro y
  let s := l.store h a
  let tmp := putPair s 10 q
  let op : Ops := [.mul acc.reg acc.reg (if den then 11 else 10)]
  have hi := acc.high
  have low : acc.reg.val≠10 ∧ acc.reg.val≠11 := by omega
  have ok : Ready op tmp := by
    cases den <;> simp [op,tmp,s,Ready,access,access.bin,Access.ready,Named.Op.lower,bank,putPair,Put,word,low,hx]
  have path : Path (block op) tmp (l.store (Function.update h acc (some (x*y))) a) := by
    apply (blockPath _ _ ok).weaken
    rw [l.setPort]
    have incl := public_pair (l.publicStore h a) 10 q (by decide) (by decide)
    cases den <;> simpa [Included,op,tmp,putPair,s,outBlock,after,access,access.bin,word,y,low,hx,Put] using
      incl.put acc.reg.val (x*y)
  exact ⟨(fetch v hq).seq path⟩

theorem accLoop {K} (c : Counter) (l : Layout K) (a : Grid K) (h : Headers) (p : Port) (n : ℕ)
    (val : ℕ → ℤ) (code : Text) (len : h c.length=some (n : ℤ))
    (ix : p≠c.index) (lf : p≠c.left) (length : c.length≠p)
    (empty : Gram.Free c h) (init : h p=some (val 0))
    (step : ∀ i : Fin n, let cur := c.env (Function.update h p (some (val i.val))) n i.val
      Nonempty (Path code (l.store cur a) (l.store (Function.update cur p (some (val (i.val+1)))) a))) :
    Nonempty (Path (c.code code) (l.store h a) (l.store (Function.update h p (some (val n))) a)) := by
  let atN (j : ℕ) := Function.update h p (some (val j))
  have zero : atN 0=h := by funext j; by_cases e : j=p <;> simp_all [atN]
  have f := c.runHeaders l atN (fun _ => a) n code (by intro j _; simp [atN,length,len])
    (by simpa [atN,Ne.symm ix] using empty.1) (by simpa [atN,Ne.symm lf] using empty.2)
  rw [← zero]
  suffices tail : Nonempty (Path (c.code code) (l.store (atN 0) a) (l.store (atN n) a)) from by simpa [atN,Function.update_idem] using tail
  apply f
  intro i
  have ineq := cursor_update c h p i.val n (val i.val) ix lf
  have outeq := cursor_update c h p i.val n (val (i.val+1)) ix lf
  simpa only [atN,ineq,outeq,Function.update_idem] using step i

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
