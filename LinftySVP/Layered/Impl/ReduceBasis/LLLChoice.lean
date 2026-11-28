import LinftySVP.Layered.Impl.ReduceBasis.LLLCacheRead

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLLCache
open Algorithm Structured Kit ArrayKernel C5 Preprocessing

def scanSetup : Ops := [.const 130 0,.add 110 (Port.reg 23) 130,.add 111 (Port.reg 28) 130]
def receive : Ops := [.const 130 0,.add (Port.reg 29) 112 130]
def scan : Text := .seq (block scanSetup) (.seq BadPair.code (block receive))
def code : Text := .seq build scan

def tagValue {m d} (B : Mat m d) := ((C5.badPair B).map (fun pair => pair.2.val)).getD 0
private def qwidth (x : ℚ) := max (bits x.num) (bits (x.den : ℤ))
private def rwid {d} (r : BadPair.Row d) := max (qwidth r.previous) (max (qwidth r.current) (qwidth r.cross))
private def broad {d} (rs : List (BadPair.Row d)) := (rs.map rwid).foldr max 0

private theorem width_ok {d} (rs : List (BadPair.Row d)) (r : BadPair.Row d) (hr : r∈rs) :
    r.width (broad rs) := by
  have le : rwid r ≤ broad rs := by
    induction rs with
    | nil => simp at hr
    | cons x xs ih =>
      change _ ≤ max (rwid x) (broad xs)
      rcases List.mem_cons.mp hr with rfl|h
      · exact le_max_left .. 
      · exact (ih h).trans (le_max_right ..)
  dsimp [rwid,qwidth] at le
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

theorem scanPath {p m d base h} (hp : 257 < p) (sep : Gram.limit p m d≤base) (bg : Store)
    (s : Static p m d base h) (B : Mat m d) :
    let g := (Gram.stage B d).grid
    let l := Gram.layout p m d hp (stage B base bg (d-1))
    Nonempty (Path scan (l.store h g) (l.store (Function.update h 29 (some (tagValue B : ℤ))) g)) := by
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
  let words := broad (BadPair.rows B)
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
      (cached hp sep B bg m₀ (Gram.stage B d) old) (width_ok _) wide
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
  exact ⟨init.seq (run.seq ret)⟩

theorem choicePath {p m d base h} (hp : 257 < p) (sep : Gram.limit p m d≤base) (bg : Store)
    (s : Static p m d base h) (B : Mat m d) (fresh : h 16=none) (free : Gram.Free counter h) :
    let g := (Gram.stage B d).grid
    Nonempty (Path code ((Gram.layout p m d hp bg).store h g)
      ((Gram.layout p m d hp (stage B base bg (d-1))).store (Function.update h 29 (some (tagValue B : ℤ))) g)) := by
  obtain ⟨f⟩ := buildPath hp sep bg s B fresh free
  obtain ⟨g⟩ := scanPath hp sep bg s B
  exact ⟨f.seq g⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLLCache
