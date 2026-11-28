import LinftySVP.Layered.Impl.ReduceBasis.Kern3CacheBuild
import LinftySVP.Layered.Impl.ReduceBasis.Kern3CacheScan

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26
open LLLCache

theorem cacheBuildT {p m d base h T X W} (hp : 257 < p) (sep : Gram.limit p m d ≤ base) (bg : Store)
    (s : LLLCache.Static p m d base h) (B : Mat m d) (G : GramWidth B W) (wd : Widths m W X)
    (E : ∀ b : Store, Env T X (Gram.layout p m d hp b) h) (lim : Gram.limit p m d ≤ T)
    (cap : base+7*(d-1) ≤ T) (dT : d ≤ T) (fresh : h 16=none) (free : Gram.Free counter h) :
    let a := (Gram.stage B d).grid
    TPath T X build ((Gram.layout p m d hp bg).store h a) ((Gram.layout p m d hp (stage B base bg (d-1))).store h a) := by
  intro a
  apply cacheCounterT counter (Gram.layout p m d hp) (stage B base bg) h a (d-1)
    (.seq (block (succOps 18 16)) workRow) s.length free (E bg).hT (by omega) (E bg).hX
  intro i
  let hh := counter.env h (d-1) i.val
  let next := Function.update hh 16 (some ((i.val+1 : ℕ) : ℤ))
  have si := s.toStatic.counter counter (by decide) (by decide) (d-1) i.val
  have si' : Gram.Static p m d next := by
    rcases si with ⟨a,b,c,e,f,g,j,k,u,v,z⟩; constructor <;> simp_all [next,hh]
  have sn : LLLCache.Static p m d base next := by
    exact ⟨si',by simp [next,hh,Counter.env,counter,s.tag],by simp [next,hh,Counter.env,counter,s.old],
      by simp [next,hh,Counter.env,counter,s.newSq],by simp [next,hh,Counter.env,counter,s.cross],
      by simp [next,hh,Counter.env,counter,s.seven],by simp [next,hh,Counter.env,counter,s.length]⟩
  have iv : hh 18=some (i.val : ℤ) := by simp [hh,Counter.env,counter]
  have inc := cacheSuccB (Gram.layout p m d hp (stage B base bg i.val)) hh a iv (E bg).hT (by omega) (E bg).hX
  have env (b : Store) : Env T X (Gram.layout p m d hp b) next :=
    ((E b).counter counter (show d-1 ≤ T by omega) i.isLt.le).set 16 (i.val+1) (by omega)
  have f := cacheRowT hp sep (stage B base bg i.val) sn B G wd env lim cap dT i (by simp [next,iv]) (by simp [next])
  rw [stage_succ]
  apply ((TPath.ofB inc).seq f).weaken
  rw [Layout.setPort]
  exact Included.add _ (by simpa using (by simp [hh,Counter.env,counter,fresh]))

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
