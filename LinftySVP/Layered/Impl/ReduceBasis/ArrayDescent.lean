import LinftySVP.Layered.Impl.ReduceBasis.ArrayFor

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

structure Descent where
  length : Port
  index : Port
  distinct : length ≠ index

def Descent.env (c : Descent) (h : Headers) (k : ℕ) := Function.update h c.index (some (k : ℤ))
def Descent.start (c : Descent) : Ops := [.const 130 0,.add c.index.reg c.length.reg 130]
def Descent.dec (c : Descent) : Ops := [.const 130 1,.sub c.index.reg c.index.reg 130]
def Descent.loop (c : Descent) (body : Text) : Text := .whilePos c.index.reg (.seq (block c.dec) body)
def Descent.code (c : Descent) (body : Text) : Text := .seq (block c.start) (c.loop body)

theorem Descent.initPath {K} (c : Descent) (l : Layout K) (h : Headers) (a : Grid K) (n : ℕ)
    (len : h c.length=some (n : ℤ)) :
    Nonempty (Path (block c.start) (l.store h a) (l.store (c.env h n) a)) := by
  have hi := c.length.high
  have ne : c.length.reg.val≠130 := by omega
  have ok : Ready c.start (l.store h a) := by
    simp [Descent.start,Ready,Access.ready,access,access.bin,Named.Op.lower,bank,after,Put,word,len,ne]
  refine ⟨(blockPath _ _ ok).weaken ?_⟩
  simp only [Descent.env,l.setPort]
  have sub := Included.add (s := l.store h a) 0 (l.publicStore h a 130 (by decide))
  simpa [Included,Descent.start,outBlock,after,access,access.bin,Put,word,ne,len] using sub.put c.index.reg.val (n : ℤ)

theorem Descent.decPath {K} (c : Descent) (l : Layout K) (h : Headers) (a : Grid K) (n : ℕ) :
    Nonempty (Path (block c.dec) (l.store (c.env h (n+1)) a) (l.store (c.env h n) a)) := by
  have hi := c.index.high
  have ne : c.index.reg.val≠130 := by omega
  have ok : Ready c.dec (l.store (c.env h (n+1)) a) := by
    simp [Descent.dec,Ready,Access.ready,access,access.bin,Named.Op.lower,bank,after,Put,word,ne,Descent.env]
  refine ⟨(blockPath _ _ ok).weaken ?_⟩
  intro j z hz
  simp only [Descent.env,l.setPort] at hz
  by_cases e : j=c.index.reg.val <;> by_cases v : j=130 <;>
    simp_all [Descent.dec,outBlock,after,access,access.bin,Put,Function.update_apply,word,Descent.env,l.setPort,
      l.publicStore h a 130 (by decide)]

theorem Descent.more {K h a b g body} (c : Descent) (l : Layout K) (k : ℕ)
    (step : Row l (c.env h k) body a b)
    (rest : Path (c.loop body) (l.store (c.env h k) b) (l.store (c.env h 0) g)) :
    Nonempty (Path (c.loop body) (l.store (c.env h (k+1)) a) (l.store (c.env h 0) g)) := by
  obtain ⟨dec⟩ := c.decPath l h a k
  exact ⟨Path.more ((k+1 : ℕ) : ℤ) (by simp [Descent.env]) (by positivity)
    (l.publicStore _ _) (dec.seq step) rest⟩

theorem Descent.done {K} (c : Descent) (l : Layout K) (h : Headers) (a : Grid K) (body : Text) :
    Nonempty (Path (c.loop body) (l.store (c.env h 0) a) (l.store (c.env h 0) a)) :=
  ⟨Path.done _ (l.publicStore _ _) 0 (by simp [Descent.env]) (by decide)⟩

theorem Descent.close {K h a b body} (c : Descent) (l : Layout K) (n : ℕ)
    (len : h c.length=some (n : ℤ)) (fresh : h c.index=none)
    (loop : Path (c.loop body) (l.store (c.env h n) a) (l.store (c.env h 0) b)) :
    Nonempty (Row l h (c.code body) a b) := by
  obtain ⟨init⟩ := c.initPath l h a n len
  refine ⟨(init.seq loop).weaken ?_⟩
  simp only [Descent.env,l.setPort]
  exact Included.add _ (by simpa using fresh)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
