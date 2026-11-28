import LinftySVP.Layered.Impl.ReduceBasis.ArrayArith
import LinftySVP.Layered.Impl.ReduceBasis.ArrayRawPairs

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

def moveTo (src : Reg) (dst : Port) : Ops := [.const 130 0,.add dst.reg src 130]

noncomputable def returnWord {K} (l : Layout K) (h : Headers) (a : Grid K)
    {s : Store} (rest : Included (l.store h a) s) (src : Reg) (dst : Port) (z : ℤ)
    (known : s src.val=some z) (low : src.val≠130) :
    Path (block (moveTo src dst)) s (l.store (Function.update h dst (some z)) a) := by
  have ok : Ready (moveTo src dst) s := by
    simp [moveTo,Ready,Access.ready,access,access.bin,Named.Op.lower,bank,word,Put,after,known,low]
  apply (blockPath _ _ ok).weaken
  rw [l.setPort]
  have old := Included.add (s := l.store h a) 0 (l.publicStore h a 130 (by decide))
  have sub := old.trans (rest.put 130 0)
  simpa [Included,moveTo,outBlock,after,access,access.bin,Put,word,known,low] using sub.put dst.reg.val z

def readField (e : Entry) (den : Bool) (dst : Port) : Text :=
  .seq (block (loadPair e 10 11)) (block (moveTo (if den then 11 else 10) dst))

noncomputable def readFieldPath {K l h a e k} (v : @AtCell K l h e k) (den : Bool) (dst : Port)
    (q : ℚ) (hq : a k=some q) :
    let z := if den then (q.den : ℤ) else q.num
    Path (readField e den dst) (l.store h a) (l.store (Function.update h dst (some z)) a) := by
  intro z
  have sub := public_pair (l.publicStore h a) 10 q (by decide) (by decide)
  refine (fetch v hq).seq (returnWord l h a sub _ dst z ?_ ?_) <;> cases den <;> simp [z,putPair,Put]

def copyIndex (src dst : Port) : Ops := moveTo src.reg dst
theorem copyIndexPath {K} (l : Layout K) (h : Headers) (a : Grid K) (src dst : Port) (z : ℤ)
    (hz : h src=some z) :
    Nonempty (Path (block (copyIndex src dst)) (l.store h a) (l.store (Function.update h dst (some z)) a)) :=
  ⟨returnWord l h a (Included.refl _) src.reg dst z ((l.port h a src).trans hz) (by have := src.high; omega)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
