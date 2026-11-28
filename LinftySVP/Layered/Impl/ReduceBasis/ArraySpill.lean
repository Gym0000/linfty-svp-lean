import LinftySVP.Layered.Impl.ReduceBasis.ArrayBanks
import LinftySVP.Layered.Impl.ReduceBasis.ArrayFor

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

theorem Layout.background_put {K} (l : Layout K) (b : Store) (h : Headers) (a : Grid K)
    (p : ℕ) (z : ℤ) (free : ∀ f, l.physical f≠p) (pub : Public p) :
    (l.withBG (Put b p z)).store h a=Put ((l.withBG b).store h a) p z := by
  classical
  have atField (bg : Store) (f : Field K) : (l.withBG bg).store h a (l.physical f)=fieldValue h a f := by
    have eq : (l.withBG bg).physical f=l.physical f := by cases f <;> rfl
    rw [← eq,(l.withBG bg).get]
  funext i
  by_cases e : ∃ f, l.physical f=i
  · obtain ⟨f,rfl⟩ := e
    rw [atField]
    change _=Function.update ((l.withBG b).store h a) p (some z) (l.physical f)
    rw [Function.update_of_ne (free f),atField]
  · have atHole (b' : Store) : (l.withBG b').store h a i=ArrayKernel.finish b' i := by
      have no : ¬∃ f, (l.withBG b').physical f=i := by
        rintro ⟨f,eq⟩; apply e; exact ⟨f,by cases f <;> exact eq⟩
      unfold Layout.store; rw [dite_eq_right no]; rfl
    rw [atHole]
    by_cases ip : i=p
    · subst i; simp [ArrayKernel.finish,show p ∉ temps from pub,Put]
    · change _=Function.update ((l.withBG b).store h a) p (some z) i
      rw [Function.update_of_ne ip,atHole]
      simp [ArrayKernel.finish,Put,Function.update_of_ne ip]

theorem Counter.runBackground {K} (c : Counter) (l : Layout K) (bg : ℕ → Store) (h : Headers)
    (a : ℕ → Grid K) (n : ℕ) (body : Text) (len : h c.length=some (n : ℤ))
    (emptyI : h c.index=none) (emptyL : h c.left=none)
    (step : ∀ i : Fin n, Nonempty (Path body ((l.withBG (bg i)).store (c.env h n i) (a i))
      ((l.withBG (bg (i.val+1))).store (c.env h n i) (a (i.val+1))))) :
    Nonempty (Path (c.code body) ((l.withBG (bg 0)).store h (a 0)) ((l.withBG (bg n)).store h (a n))) := by
  let s (i : ℕ) (e : Headers) := (l.withBG (bg i)).store e (a i)
  let loop := Named.Stmt.whilePos c.left.reg (.seq body (block c.tick))
  have go (k j : ℕ) (eq : j+k=n) : Nonempty (Path loop (s j (c.env h n j)) (s n (c.env h n n))) := by
    induction k generalizing j with
    | zero =>
      have ej : j=n := by omega
      subst j
      exact ⟨Path.done _ ((l.withBG _).publicStore _ _) 0 (by simp [s,Counter.env]) (by decide)⟩
    | succ k ih =>
      have hj : j<n := by omega
      obtain ⟨f⟩ := step ⟨j,hj⟩
      obtain ⟨g⟩ := c.tickPath (l.withBG (bg (j+1))) h (a (j+1)) len hj
      obtain ⟨tail⟩ := ih (j+1) (by omega)
      exact ⟨Path.more ((n-j : ℕ) : ℤ) (by simp [s,Counter.env]) (by omega)
        ((l.withBG _).publicStore _ _) (f.seq g) tail⟩
  obtain ⟨init⟩ := c.initPath (l.withBG (bg 0)) h (a 0) n len
  obtain ⟨rest⟩ := go n 0 (by simp)
  refine ⟨(init.seq rest).weaken ?_⟩
  simp only [s,Counter.env,Layout.setPort]
  apply (Included.add (s := (l.withBG (bg n)).store h (a n)) (i := c.index.reg.val) (n : ℤ) (by simpa using emptyI)).trans
  apply Included.add
  have ne : c.left.reg.val≠c.index.reg.val := fun e => c.ir (Port.reg_inj.mp e).symm
  simp [Put,ne,emptyL]

/-- Bind an address or index computed by a short deterministic block. -/
theorem scope {K} (l₁ l₂ : Layout K) (h : Headers) (p : Port) (z : ℤ) (fresh : h p=none)
    {a b : Grid K} {prep text : Text}
    (f : Path prep (l₁.store h a) (l₁.store (Function.update h p (some z)) a))
    (g : Path text (l₁.store (Function.update h p (some z)) a) (l₂.store (Function.update h p (some z)) b)) :
    Nonempty (Path (.seq prep text) (l₁.store h a) (l₂.store h b)) := by
  refine ⟨(f.seq g).weaken ?_⟩
  rw [l₂.setPort]; exact Included.add _ (by simpa using fresh)

def succOps (src dst : Port) : Ops := [.const 130 1,.add dst.reg src.reg 130]
theorem succPath {K} (l : Layout K) (h : Headers) (a : Grid K) (src dst : Port) (n : ℕ)
    (val : h src=some (n : ℤ)) :
    Nonempty (Path (block (succOps src dst)) (l.store h a) (l.store (Function.update h dst (some (n+1 : ℕ))) a)) := by
  have high := src.high; have ne : src.reg.val≠130 := by omega
  have ok : Ready (succOps src dst) (l.store h a) := by
    simp [succOps,Ready,access,access.bin,after,Access.ready,Put,word,Named.Op.lower,bank,ne,val]
  refine ⟨(blockPath _ _ ok).weaken ?_⟩; rw [l.setPort]
  have sub := Included.add (s := l.store h a) 1 (l.publicStore h a 130 (by decide))
  simpa [Included,succOps,outBlock,after,Put,word,access,access.bin,val,ne] using sub.put dst.reg.val ((n : ℤ)+1)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
