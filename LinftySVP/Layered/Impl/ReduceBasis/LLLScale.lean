import LinftySVP.Layered.Impl.ReduceBasis.ArrayRegister

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel

def scaleCell (src dst : Entry) (factor : Port) : Text := .seq (block (loadPair src 10 11))
  (.seq (block [.const 130 0,.add 12 factor.reg 130,.const 13 1]) (.seq (Rational.code .mul) (block (savePair dst 10 11))))

theorem scalePath {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K}
    {e f i j} (src : AtCell l h e i) (dst : AtCell l h f j) (factor : Port)
    (q : ℚ) (z : ℤ) (read : a i=some q) (reg : h factor=some z) :
    Nonempty (Row l h (scaleCell e f factor) a (Function.update a j (some (q*(z : ℚ))))) := by
  let s := l.store h a
  let u := putPair s 10 q
  let b : Ops := [.const 130 0,.add 12 factor.reg 130,.const 13 1]
  have hi := factor.high
  have off : factor.reg.val≠10 ∧ factor.reg.val≠11 ∧ factor.reg.val≠130 := by omega
  have ok : Ready b u := by
    simp [b,Ready,Named.Op.lower,bank,Access.ready,after,access,access.bin,Put,word,u,putPair,s,reg,off]
  have add : Path (block b) u (putPair u 12 (z : ℚ)) := by
    apply (blockPath _ _ ok).weaken
    have sub := Included.add (s := u) 0 (show u 130=none by simp [u,putPair,Put,s,l.publicStore h a 130 (by decide)])
    simpa [Included,b,outBlock,after,access,access.bin,putPair,word,Put,u,s,reg,off] using (sub.put 12 z).put 13 1
  let run := rational .mul q (z : ℚ) (by simp [Known,u,putPair,Put]) (pair_known u 12 (z : ℚ))
  have clean : finish (putPair u 12 (z : ℚ))=s := by
    funext i; by_cases hi : i∈temps
    · simp [finish,hi,s,l.publicStore h a i hi]
    · have ex (k : ℕ) (hk : k∈temps) : i≠k := fun eq => hi (eq ▸ hk)
      simp [finish,hi,u,putPair,Put,ex 10 (by decide),ex 11 (by decide),ex 12 (by decide),ex 13 (by decide)]
  exact ⟨(fetch src read).seq (add.seq (run.seq (clean.symm ▸ writeCell (a := a) dst (q*(z : ℚ)))))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
