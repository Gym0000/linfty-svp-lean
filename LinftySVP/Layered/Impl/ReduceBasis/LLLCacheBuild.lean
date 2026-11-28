import LinftySVP.Layered.Impl.ReduceBasis.LLLCacheLayout

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLLCache
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def tag : Text := .seq (block (wordPair 16)) (block (savePair (dest 23) 10 11))
def packCode : Text := .seq tag (.seq (copy (Gram.sqCell 18) (dest 24))
  (.seq (copy (Gram.sqCell 16) (dest 25)) (copy Gram.ratioCell (dest 26))))
def workRow : Text := .seq (dot 0 (Gram.basisCol 16) (Gram.gsCol 18) Gram.ratioCell) packCode
def build : Text := counter.code (.seq (block (succOps 18 16)) workRow)

private theorem fieldPath {p m d base h} (hp : 257 < p) (sep : Gram.limit p m d≤base) (bg : Store)
    (s : Static p m d base h) (a : Gram.Data m d) (i : ℕ) (iv : h 18=some (i : ℤ))
    {e k} (src : AtCell (Gram.layout p m d hp bg) h e k) {q : ℚ} (v : a.grid k=some q)
    (port : Port) (off : ℕ) (ptr : h port=some ((base+off : ℕ) : ℤ)) :
    Nonempty (Path (copy e (dest port)) ((Gram.layout p m d hp bg).store h a.grid)
      ((Gram.layout p m d hp (putPair bg (base+7*i+off) q)).store h a.grid)) :=
  ⟨(fetch src v).seq (write hp bg s sep a i iv port off ptr q)⟩

theorem row_run {p m d base h} (hp : 257 < p) (sep : Gram.limit p m d≤base) (bg : Store)
    (s : Static p m d base h) (B : Mat m d) (i : Fin (d-1))
    (iv : h 18=some (i.val : ℤ)) (jv : h 16=some ((i.val+1 : ℕ) : ℤ)) :
    let a := Gram.stage B d
    Nonempty (Path workRow ((Gram.layout p m d hp bg).store h a.grid)
      ((Gram.layout p m d hp (pack (base+7*i.val) (row B i) bg)).store h a.grid)) := by
  intro a
  let j := second i
  let z := row B i
  let mid := {a with ratio := some z.cross}
  let pos := base+7*i.val
  let b₁ := putPair bg pos (j.val : ℚ)
  let b₂ := putPair b₁ (pos+1) z.previous
  let b₃ := putPair b₂ (pos+3) z.current
  let f := dotPath (l := Gram.layout p m d hp bg) (a := a.grid) 0 s.n (s.toStatic.basisView (j := j) jv)
    (s.toStatic.starView (j := first i) iv) s.toStatic.ratioAt (col B j) (rationalGS B (first i))
    (fun _ => rfl) (by intro x; simp [a,Gram.stage,Gram.Data.grid])
  have dotRun : Row (Gram.layout p m d hp bg) h (dot 0 (Gram.basisCol 16) (Gram.gsCol 18) Gram.ratioCell) a.grid mid.grid := by
    simpa only [Gram.updateRatio,mid,z,j,row] using f
  let saveTag := write hp bg s sep mid i.val iv 23 0 (by simpa using s.tag) (j.val : ℚ)
  have wt := wordPairPath (Gram.layout p m d hp bg) h mid.grid 16 (j.val : ℤ) jv
  have tagRun : Path tag ((Gram.layout p m d hp bg).store h mid.grid) ((Gram.layout p m d hp b₁).store h mid.grid) := by
    simpa only [Int.cast_natCast,Nat.add_zero,tag,b₁,pos,Gram.layout,Layout.withBG] using wt.seq saveTag
  obtain ⟨old⟩ := fieldPath hp sep b₁ s mid i.val iv (s.toStatic.sqAt (j := first i) iv)
    (q := z.previous) (by simp [mid,a,z,row,Gram.stage,Gram.Data.grid]) 24 1 s.old
  obtain ⟨newSq⟩ := fieldPath hp sep b₂ s mid i.val iv (s.toStatic.sqAt (j := j) jv)
    (q := z.current) (by simp [mid,a,z,j,row,Gram.stage,Gram.Data.grid]) 25 3 s.newSq
  obtain ⟨cross⟩ := fieldPath hp sep b₃ s mid i.val iv s.toStatic.ratioAt (q := z.cross) rfl 26 5 s.cross
  refine ⟨(dotRun.seq (tagRun.seq (old.seq (newSq.seq cross)))).weaken ?_⟩
  apply Gram.grid_le
  intro k q hk; cases k <;> simp_all [mid,a,Gram.stage,Gram.Data.grid]

theorem buildPath {p m d base h} (hp : 257 < p) (sep : Gram.limit p m d≤base) (bg : Store)
    (s : Static p m d base h) (B : Mat m d) (fresh : h 16=none)
    (free : Gram.Free counter h) :
    let a := (Gram.stage B d).grid
    Nonempty (Path build ((Gram.layout p m d hp bg).store h a)
      ((Gram.layout p m d hp (stage B base bg (d-1))).store h a)) := by
  intro a
  apply counter.runBackground (Gram.layout p m d hp) (stage B base bg) h (fun _ => a) (d-1)
    (.seq (block (succOps 18 16)) workRow) s.length free.1 free.2
  intro i
  let hh := counter.env h (d-1) i.val
  let next := Function.update hh 16 (some ((i.val+1 : ℕ) : ℤ))
  have si := s.toStatic.counter counter (by decide) (by decide) (d-1) i.val
  have si' : Gram.Static p m d next := by
    rcases si with ⟨a,b,c,e,f,g,j,k,u,v,z⟩; constructor <;> simp_all [next,hh]
  have sn : Static p m d base next := by
    exact ⟨si',by simp [next,hh,Counter.env,counter,s.tag],by simp [next,hh,Counter.env,counter,s.old],
      by simp [next,hh,Counter.env,counter,s.newSq],by simp [next,hh,Counter.env,counter,s.cross],
      by simp [next,hh,Counter.env,counter,s.seven],by simp [next,hh,Counter.env,counter,s.length]⟩
  have iv : hh 18=some (i.val : ℤ) := by simp [hh,Counter.env,counter]
  have emp : hh 16=none := by simp [hh,Counter.env,counter,fresh]
  obtain ⟨inc⟩ := succPath (Gram.layout p m d hp (stage B base bg i.val)) hh a 18 16 i.val iv
  obtain ⟨f⟩ := row_run hp sep (stage B base bg i.val) sn B i (by simp [next,iv]) (by simp [next])
  rw [stage_succ]
  exact scope _ _ hh 16 _ emp inc f

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLLCache
