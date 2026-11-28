import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLTableFeesV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideGramOperandsV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLLCache
open Algorithm Structured Kit ArrayKernel C5 SlideArrayCost Preprocessing FasterSVP.GDD26
open private LLLCache.fieldPath from LinftySVP.Layered.Impl.ReduceBasis.LLLCacheBuild

private theorem counterBackground {K} (c : Counter) (l : Layout K) (bg : ℕ → Store) (h : Headers)
    (a : ℕ → Grid K) (n units : ℕ) (body : Text) (len : h c.length=some (n : ℤ))
    (emptyI : h c.index=none) (emptyL : h c.left=none)
    (step : ∀ i : Fin n, Within body ((l.withBG (bg i)).store (c.env h n i) (a i))
      ((l.withBG (bg (i.val+1))).store (c.env h n i) (a (i.val+1))) units) :
    Within (c.code body) ((l.withBG (bg 0)).store h (a 0)) ((l.withBG (bg n)).store h (a n)) (5+(units+6)*n) := by
  let s (i : ℕ) (e : Headers) := (l.withBG (bg i)).store e (a i)
  let loop := Named.Stmt.whilePos c.left.reg (.seq body (block c.tick))
  have go (k j : ℕ) (eq : j+k=n) : Within loop (s j (c.env h n j)) (s n (c.env h n n)) (3+(units+6)*k) := by
    induction k generalizing j with
    | zero =>
      have ej : j=n := by omega
      subst j
      exact ⟨Path.done _ ((l.withBG _).publicStore _ _) 0 (by simp [s,Counter.env]) (by decide),le_rfl⟩
    | succ k ih =>
      have hj : j<n := by omega
      obtain ⟨f,ef⟩ := step ⟨j,hj⟩
      obtain ⟨g,eg⟩ := Within.ofStraight (c.tickPath (l.withBG (bg (j+1))) h (a (j+1)) len hj) (show SlideStraightCost.price (block c.tick)=some 3 from rfl)
      obtain ⟨tail,et⟩ := ih (j+1) (by omega)
      refine ⟨Path.more ((n-j : ℕ) : ℤ) (by simp [s,Counter.env]) (by omega)
        ((l.withBG _).publicStore _ _) (f.seq g) tail,?_⟩
      change 3+(f.budget.steps+g.budget.steps+tail.budget.steps) ≤ _
      rw [Nat.mul_succ]; omega
  obtain ⟨init,ei⟩ := Within.ofStraight (c.initPath (l.withBG (bg 0)) h (a 0) n len) (show SlideStraightCost.price (block c.start)=some 2 from rfl)
  obtain ⟨rest,er⟩ := go n 0 (by simp)
  refine ⟨(init.seq rest).weaken ?_,?_⟩
  swap
  · change init.budget.steps+rest.budget.steps ≤ _; omega
  simp only [s,Counter.env,Layout.setPort]
  apply (Included.add (s := (l.withBG (bg n)).store h (a n)) (i := c.index.reg.val) (n : ℤ) (by simpa using emptyI)).trans
  apply Included.add
  have ne : c.left.reg.val≠c.index.reg.val := fun e => c.ir (Port.reg_inj.mp e).symm
  simp [Put,ne,emptyL]

private theorem rowPaid {p m d base h W} (hp : 257 < p) (sep : Gram.limit p m d≤base) (bg : Store)
    (s : Static p m d base h) (B : Mat m d) (G : Kern.GramWidth B W) (i : Fin (d-1))
    (iv : h 18=some (i.val : ℤ)) (jv : h 16=some ((i.val+1 : ℕ) : ℤ)) :
    let a := Gram.stage B d
    Within workRow ((Gram.layout p m d hp bg).store h a.grid)
      ((Gram.layout p m d hp (pack (base+7*i.val) (row B i) bg)).store h a.grid) (dotFee m W+(11+(16+(16+16)))) := by
  intro a
  let j := second i
  let z := row B i
  let mid := {a with ratio := some z.cross}
  let pos := base+7*i.val
  let b₁ := putPair bg pos (j.val : ℚ)
  let b₂ := putPair b₁ (pos+1) z.previous
  let b₃ := putPair b₂ (pos+3) z.current
  let f := dotBound (l := Gram.layout p m d hp bg) (a := a.grid) 0 s.n (s.toStatic.basisView (j := j) jv)
    (s.toStatic.starView (j := first i) iv) s.toStatic.ratioAt (col B j) (rationalGS B (first i))
    (fun _ => rfl) (by intro x; simp [a,Gram.stage,Gram.Data.grid]) W (fun x => G.basis x j) (G.gs (first i))
  have dotRun : Within (dot 0 (Gram.basisCol 16) (Gram.gsCol 18) Gram.ratioCell) ((Gram.layout p m d hp bg).store h a.grid) ((Gram.layout p m d hp bg).store h mid.grid) (dotFee m W) := by
    simpa only [Gram.updateRatio,mid,z,j,row] using f
  let saveTag := write hp bg s sep mid i.val iv 23 0 (by simpa using s.tag) (j.val : ℚ)
  have wt := wordPairPath (Gram.layout p m d hp bg) h mid.grid 16 (j.val : ℤ) jv
  have tagRun : Path tag ((Gram.layout p m d hp bg).store h mid.grid) ((Gram.layout p m d hp b₁).store h mid.grid) := by
    simpa only [Int.cast_natCast,Nat.add_zero,tag,b₁,pos,Gram.layout,Layout.withBG] using wt.seq saveTag
  obtain ⟨old⟩ := LLLCache.fieldPath hp sep b₁ s mid i.val iv (s.toStatic.sqAt (j := first i) iv)
    (q := z.previous) (by simp [mid,a,z,row,Gram.stage,Gram.Data.grid]) 24 1 s.old
  obtain ⟨newSq⟩ := LLLCache.fieldPath hp sep b₂ s mid i.val iv (s.toStatic.sqAt (j := j) jv)
    (q := z.current) (by simp [mid,a,z,j,row,Gram.stage,Gram.Data.grid]) 25 3 s.newSq
  obtain ⟨cross⟩ := LLLCache.fieldPath hp sep b₃ s mid i.val iv s.toStatic.ratioAt (q := z.cross) rfl 26 5 s.cross
  have a₁ := Within.ofStraight ⟨tagRun⟩ (show SlideStraightCost.price tag=some 11 from rfl)
  have a₂ := Within.ofStraight ⟨old⟩ (show SlideStraightCost.price (copy _ _)=some 16 from rfl)
  have a₃ := Within.ofStraight ⟨newSq⟩ (show SlideStraightCost.price (copy _ _)=some 16 from rfl)
  have a₄ := Within.ofStraight ⟨cross⟩ (show SlideStraightCost.price (copy _ _)=some 16 from rfl)
  apply (dotRun.seq (a₁.seq (a₂.seq (a₃.seq a₄)))).weaken
  apply Gram.grid_le
  intro k q hk; cases k <;> simp_all [mid,a,Gram.stage,Gram.Data.grid]

def buildFee (m d W : ℕ) := 5+((2+(dotFee m W+(11+(16+(16+16)))))+6)*(d-1)

theorem buildPaid {p m d base h W} (hp : 257 < p) (sep : Gram.limit p m d≤base) (bg : Store)
    (s : Static p m d base h) (B : Mat m d) (G : Kern.GramWidth B W) (fresh : h 16=none)
    (free : Gram.Free counter h) :
    let a := (Gram.stage B d).grid
    Within build ((Gram.layout p m d hp bg).store h a)
      ((Gram.layout p m d hp (stage B base bg (d-1))).store h a) (buildFee m d W) := by
  intro a
  apply counterBackground counter (Gram.layout p m d hp) (stage B base bg) h (fun _ => a) (d-1) _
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
  have f := rowPaid hp sep (stage B base bg i.val) sn B G i (by simp [next,iv]) (by simp [next])
  rw [stage_succ]
  have init := Within.ofStraight ⟨inc⟩ (show SlideStraightCost.price (block (succOps 18 16))=some 2 from rfl)
  apply (init.seq f).weaken
  rw [Layout.setPort]; exact Included.add _ (by simpa using emp)

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLLCache
