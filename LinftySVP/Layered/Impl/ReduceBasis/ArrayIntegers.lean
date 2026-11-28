import LinftySVP.Layered.Impl.ReduceBasis.ArrayCells

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

def literal (z : ℤ) (dst : Entry) : Text :=
  .seq (block [.const 10 z,.const 11 1]) (block (savePair dst 10 11))

noncomputable def literalPath {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K}
    {e k} (dst : AtCell l h e k) (z : ℤ) :
    Row l h (literal z e) a (Function.update a k (some (z : ℚ))) := by
  let s := l.store h a
  have ok : Ready [.const 10 z,.const 11 1] s := by simp [Ready,Access.ready,access,Named.Op.lower,bank]
  have first := blockPath _ s ok
  have e : outBlock [.const 10 z,.const 11 1] s=putPair s 10 (z : ℚ) := by
    simp [outBlock,after,access,putPair]
  exact (e ▸ first).seq (writeCell dst _)

def roundCell (x dst : Entry) : Text := .seq (block (loadPair x 10 11)) (.seq Rounding.code
  (.seq (block [.const 130 0,.add 10 12 130,.const 11 1]) (block (savePair dst 10 11))))

private noncomputable def rounded (s : Store) (pub : PublicStore s) (q : ℚ) :
    Path Rounding.code (putPair s 10 q) (Put s 12 (round q)) := by
  let B := max (bits q.num) (bits (q.den : ℤ))
  refine ⟨⟨4,257,3*B+2⟩,∅,?_⟩
  intro w m hw rep
  obtain ⟨cap,wide⟩ := hw; change 257≤w.hi at cap
  have pair := pair_known s 10 q
  obtain ⟨st,fr,val,_⟩ := Rounding.run (w := w) (B := B) (rep _ _ pair.1) (rep _ _ pair.2)
    q.den_pos (le_max_left ..) (le_max_right ..) (by omega) wide
  rw [Rat.num_div_den] at val
  have init : Represents s m := fun i z hz => rep _ _ (public_pair pub 10 q (by decide) (by decide) i z hz)
  have rf := fr.mono (show ({12,13} : Finset ℕ) ⊆ temps by decide)
  have keep := represents_frame pub init rf
  refine ⟨_,4,st,le_rfl,by simpa using rf,?_⟩
  intro i z hz; by_cases eq : i=12
  · subst i; simpa [Put,val] using hz
  · exact keep i z (by simpa [Put,eq] using hz)

noncomputable def roundPath {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K}
    {e f i j} (src : AtCell l h e i) (dst : AtCell l h f j) (x : ℚ) (val : a i=some x) :
    Row l h (roundCell e f) a (Function.update a j (some ((round x : ℤ) : ℚ))) := by
  let s := l.store h a
  let z : ℤ := round x
  let b : Ops := [.const 130 0,.add 10 12 130,.const 11 1]
  have ok : Ready b (Put s 12 z) := by
    simp [b,Ready,Access.ready,access,access.bin,Named.Op.lower,bank,after,word,Put]
  have transfer : Path (block b) (Put s 12 z) (putPair s 10 (z : ℚ)) := by
    apply (blockPath b _ ok).weaken
    intro i q hi
    by_cases a : i=130 <;> by_cases c : i=12 <;>
      simp_all [b,outBlock,after,Put,putPair,word,access,access.bin,Function.update_apply,
        show s 130=none from l.publicStore h _ 130 (by decide),show s 12=none from l.publicStore h _ 12 (by decide)]
  exact (fetch src val).seq ((rounded s (l.publicStore h a) x).seq (transfer.seq (writeCell dst _)))

def negateCell (x dst : Entry) : Text := .seq (block (loadPair x 10 11))
  (.seq (block [.const 130 0,.sub 10 130 10]) (block (savePair dst 10 11)))

noncomputable def negatePath {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K}
    {e f i j} (src : AtCell l h e i) (dst : AtCell l h f j) (x : ℚ) (val : a i=some x) :
    Row l h (negateCell e f) a (Function.update a j (some (-x))) := by
  let s := l.store h a
  let b : Ops := [.const 130 0,.sub 10 130 10]
  have ok : Ready b (putPair s 10 x) := by simp [b,Ready,Access.ready,access,access.bin,Named.Op.lower,bank,after,word,putPair,Put]
  have mid : Path (block b) (putPair s 10 x) (putPair s 10 (-x)) := by
    apply (blockPath b _ ok).weaken
    intro i q hi
    by_cases a : i=130 <;> by_cases c : i=10 <;> by_cases d : i=11 <;>
      simp_all [b,outBlock,after,Put,putPair,word,access,access.bin,Function.update_apply,
        show s 130=none from l.publicStore h _ 130 (by decide)]
  exact (fetch src val).seq (mid.seq (writeCell dst _))

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
