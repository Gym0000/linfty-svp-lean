import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLCacheFeesV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLLCache
open Algorithm Structured Kit ArrayKernel C5 SlideArrayCost Preprocessing
open private LLLCache.broad LLLCache.width_ok from LinftySVP.Layered.Impl.ReduceBasis.LLLChoice

theorem scanPaid {p m d base h} (hp : 257 < p) (sep : Gram.limit p m d≤base) (bg : Store)
    (s : Static p m d base h) (B : Mat m d) :
    let g := (Gram.stage B d).grid
    let l := Gram.layout p m d hp (stage B base bg (d-1))
    Within scan (l.store h g) (l.store (Function.update h 29 (some (tagValue B : ℤ))) g) (3+(37*(d-1)+8+2)) := by
  intro g l
  let a := l.store h g
  let ins := Put (Put a 110 base) 111 (d-1 : ℕ)
  have ok : Ready scanSetup a := by
    simp [scanSetup,Ready,after,access,access.bin,Access.ready,word,Put,Named.Op.lower,bank,Port.reg,a,s.tag,s.length,
      show l.store h g 183=some (base : ℤ) from (l.port h g 23).trans s.tag,
      show l.store h g 188=some ((d-1 : ℕ) : ℤ) from (l.port h g 28).trans s.length]
  have init : Path (block scanSetup) a ins := by
    apply (blockPath _ _ ok).weaken
    have sub := Included.add (s := a) 0 (l.publicStore h g 130 (by decide))
    simpa [Included,scanSetup,outBlock,after,access,access.bin,word,Put,ins,a,s.tag,s.length,
      show (Port.reg 23).val=183 from rfl,show (Port.reg 28).val=188 from rfl,
      show l.store h g 183=some (base : ℤ) from (l.port h g 23).trans s.tag,
      show l.store h g 188=some ((d-1 : ℕ) : ℤ) from (l.port h g 28).trans s.length] using
        (sub.put 110 (base : ℤ)).put 111 ((d-1 : ℕ) : ℤ)
  let words := LLLCache.broad (BadPair.rows B)
  let price : Budget := ⟨37*(d-1)+8,max d (base+7*(d-1)),5*words+5⟩
  let hit := (tagValue B : ℤ)
  let run : Path BadPair.code ins (Put a 112 hit) := by
    refine ⟨price,∅,?_⟩
    intro w m₀ fit rep
    have sup : Included a ins := (Included.add _ (l.publicStore h g 110 (by decide))).trans
      (Included.add _ (by simp [Put,a,l.publicStore h g 111 (by decide)]))
    have old : Represents a m₀ := fun i z hz => rep _ _ (sup i z hz)
    obtain ⟨cap,wide⟩ := fit
    change max d (base+7*(d-1))≤w.hi at cap
    have hi : 257 < base := (outside hp base sep).1
    obtain ⟨v,k,path,bound,fr,res⟩ := BadPair.run B (rep _ _ (by simp [ins,Put]))
      (rep _ _ (by simp [ins,Put,BadPair.rows_length])) hi (by rw [BadPair.rows_length]; omega) (by omega)
      (cached hp sep B bg m₀ (Gram.stage B d) old) (LLLCache.width_ok _) wide
    have same := fr.mono (show BadPair.writes ⊆ temps by decide)
    refine ⟨v,k,path,by simpa [price,BadPair.rows_length] using bound,by simpa using same,?_⟩
    intro i z hz; by_cases eq : i=112
    · subst i; simpa [Put,hit,tagValue,res] using hz
    · exact (represents_frame (l.publicStore h g) old same) i z (by simpa [Put,eq] using hz)
  have ready : Ready receive (Put a 112 hit) := by
    simp [receive,Ready,Access.ready,Named.Op.lower,bank,after,access,access.bin,Put,word]
  have ret : Path (block receive) (Put a 112 hit) (l.store (Function.update h 29 (some hit)) g) := by
    apply (blockPath _ _ ready).weaken
    rw [l.setPort]
    have extra := (Included.add hit (l.publicStore h g 112 (by decide))).trans
      (Included.add (i := 130) 0 (by simp [Put,l.publicStore h g 130 (by decide)]))
    simpa [Included,receive,outBlock,after,access,access.bin,word,Put,a] using extra.put (Port.reg 29).val hit
  have first := Within.ofStraight ⟨init⟩ (show SlideStraightCost.price (block scanSetup)=some 3 from rfl)
  have last := Within.ofStraight ⟨ret⟩ (show SlideStraightCost.price (block receive)=some 2 from rfl)
  exact first.seq ((show Within BadPair.code _ _ (37*(d-1)+8) from ⟨run,le_rfl⟩).seq last)

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLLCache

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit C5 ArrayKernel SlideArrayCost LLL
open private LLLCache.stage_outside from LinftySVP.Layered.Impl.ReduceBasis.LLLCacheContract

theorem choosePaid {p m d h W} (hp : 257 < p) (bg : Store) (s : LLLCache.Static p m d (cacheBase p m d) h)
    (C : Mat m d) (G : Kern.GramWidth C W) (a : StateData m d) (g : a.gram=Gram.stage C d)
    (fresh : h 16=none) (free : Gram.Free LLLCache.counter h) :
    let l := layout p m d hp bg
    Within LLLCache.code (l.store h a.grid)
      (l.store (Function.update h 29 (some (LLLCache.tagValue C : ℤ))) a.grid) (LLLCache.buildFee m d W+(3+(37*(d-1)+8+2))) := by
  intro l
  rw [gramStore,gramStore,g]
  let sh := shadow p hp bg a
  have construct := LLLCache.buildPaid hp (cache_bounds hp).1 sh s C G fresh free
  apply (construct.seq (LLLCache.scanPaid hp (cache_bounds hp).1 sh s C)).weaken
  apply (Gram.layout p m d hp).background_inc
  intro i _ z hz
  by_cases e : i < cacheBase p m d ∨ cacheBase p m d+7*(d-1) ≤ i
  · rw [LLLCache.stage_outside _ _ _ _ _ e]; exact hz
  · have hole := shadow_free hp bg a i (by omega) (by omega)
    change shadow p hp bg a i=some z at hz
    rw [hole] at hz; contradiction

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
