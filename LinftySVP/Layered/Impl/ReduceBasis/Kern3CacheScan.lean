import LinftySVP.Layered.Impl.ReduceBasis.Kern3Widths

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26
open LLLCache
open private LLLCache.broad LLLCache.width_ok from LinftySVP.Layered.Impl.ReduceBasis.LLLChoice

theorem cacheScanT {T X p m d base h} (hp : 257 < p) (sep : Gram.limit p m d ≤ base) (bg : Store)
    (s : LLLCache.Static p m d base h) (B : Mat m d) (cap : base+7*(d-1) ≤ T) (dT : d ≤ T) (hX : T.size ≤ X)
    (wide : 5*LLLCache.broad (BadPair.rows B)+5 ≤ X) :
    let g := (Gram.stage B d).grid
    let l := Gram.layout p m d hp (stage B base bg (d-1))
    TPath T X scan (l.store h g) (l.store (Function.update h 29 (some (tagValue B : ℤ))) g) := by
  intro g l
  have hi := (LLLCache.outside hp base sep).1
  have hT : 257 ≤ T := by omega
  let a := l.store h g
  let ins := Put (Put a 110 base) 111 (d-1 : ℕ)
  have ok : Ready scanSetup a := by
    simp [scanSetup,Ready,after,access,access.bin,Access.ready,word,Put,Named.Op.lower,bank,Port.reg,a,s.tag,s.length,
      show l.store h g 183=some (base : ℤ) from (l.port h g 23).trans s.tag,
      show l.store h g 188=some ((d-1 : ℕ) : ℤ) from (l.port h g 28).trans s.length]
  have init : BPath T X (block scanSetup) a ins 3 := by
    refine ofBlock ok (by omega) ?_ ?_
    · have vb := (l.port h g 23).trans s.tag
      have vn := (l.port h g 28).trans s.length
      change l.store h g 183=some (base : ℤ) at vb
      change l.store h g 188=some ((d-1 : ℕ) : ℤ) at vn
      simp [scanSetup,BlockBd,after,access,access.bin,word,Put,Port.reg,a,vb,vn,Function.update_apply]
      bd_close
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
  have keep := Included.add (s := a) hit (l.publicStore h g 112 (by decide))
  have tagT := (Kern2.tag_le B).trans dT
  have ret := moveB l h g keep 112 29 hit (by simp [Put]) (by decide) hT (bits_nat ((Nat.size_le_size tagT).trans hX))
  exact TPath.ofB (init.seq ((show BPath T X BadPair.code ins (Put a 112 hit) (37*(d-1)+8) from
    ⟨run,⟨le_rfl,max_le dT cap,wide⟩⟩).seq ret))

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
