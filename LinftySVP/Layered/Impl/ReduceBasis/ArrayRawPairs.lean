import LinftySVP.Layered.Impl.ReduceBasis.ArraySpill

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

def Outside {K} (l : Layout K) (p : ℕ) := 257 < p ∧ ∀ f, l.physical f≠p

theorem Outside.public {K l p} (x : @Outside K l p) : Public p := by
  have := x.1; simp [Public,temps,show ctl=256 from rfl]; omega

theorem Layout.background_pair {K} (l : Layout K) (bg : Store) (h : Headers) (a : Grid K)
    (p : ℕ) (q : ℚ) (fst : Outside l p) (snd : Outside l (p+1)) :
    (l.withBG (putPair bg p q)).store h a=putPair ((l.withBG bg).store h a) p q := by
  unfold putPair
  rw [l.background_put _ h a (p+1) _ snd.2 snd.public,l.background_put _ h a p _ fst.2 fst.public]

noncomputable def spill {K} (l : Layout K) (bg : Store) (h : Headers) (a : Grid K)
    (e : Entry) (p : ℕ) (q : ℚ) (fst : Outside l p) (snd : Outside l (p+1))
    (head : e.header ((l.withBG bg).store h a)) (ptr : e.address ((l.withBG bg).store h a)=p) :
    Path (block (savePair e 10 11)) (putPair ((l.withBG bg).store h a) 10 q)
      ((l.withBG (putPair bg p q)).store h a) := by
  let s := (l.withBG bg).store h a
  have pub := (l.withBG bg).publicStore h a
  have inc := public_pair pub 10 q (by decide) (by decide)
  obtain ⟨head',eq⟩ := header_lift head inc
  obtain ⟨ok,out⟩ := e.save q p head' (eq.trans ptr) fst.1 (pair_known s 10 q)
  apply (blockPath _ _ ok).weaken
  rw [out,l.background_pair bg h a p q fst snd]
  apply Included.pair
  apply inc.trans (prep_includes e ?_ ?_) <;> simp [putPair,Put,s,pub 130 (by decide),pub 131 (by decide)]

def wordPair (p : Port) : Ops := [.const 130 0,.add 10 p.reg 130,.const 11 1]

noncomputable def wordPairPath {K} (l : Layout K) (h : Headers) (a : Grid K) (p : Port) (z : ℤ)
    (known : h p=some z) : Path (block (wordPair p)) (l.store h a) (putPair (l.store h a) 10 (z : ℚ)) := by
  have high := p.high; have other : p.reg.val≠130 := by omega
  have ok : Ready (wordPair p) (l.store h a) := by
    simp [wordPair,Ready,after,access,access.bin,Access.ready,Named.Op.lower,bank,word,Put,other,known]
  apply (blockPath _ _ ok).weaken
  intro i q hi; by_cases ht : i=130 <;>
    simp_all [wordPair,outBlock,after,Put,putPair,word,access,access.bin,Function.update_apply,
      l.publicStore h a 130 (by decide)]

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
