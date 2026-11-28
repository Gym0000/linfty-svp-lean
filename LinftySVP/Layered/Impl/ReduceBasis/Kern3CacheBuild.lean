import LinftySVP.Layered.Impl.ReduceBasis.Kern3CacheCells

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26
open LLLCache

theorem cacheRowT {p m d base h T X W} (hp : 257 < p) (sep : Gram.limit p m d ≤ base) (bg : Store)
    (s : LLLCache.Static p m d base h) (B : Mat m d) (G : GramWidth B W) (wd : Widths m W X)
    (E : ∀ b : Store, Env T X (Gram.layout p m d hp b) h) (lim : Gram.limit p m d ≤ T)
    (cap : base+7*(d-1) ≤ T) (dT : d ≤ T) (i : Fin (d-1)) (iv : h 18=some (i.val : ℤ))
    (jv : h 16=some ((i.val+1 : ℕ) : ℤ)) :
    let a := Gram.stage B d
    TPath T X workRow ((Gram.layout p m d hp bg).store h a.grid)
      ((Gram.layout p m d hp (LLLCache.pack (base+7*i.val) (row B i) bg)).store h a.grid) := by
  intro a
  let j := second i
  let z := row B i
  let mid := {a with ratio := some z.cross}
  let pos := base+7*i.val
  let b₁ := putPair bg pos (j.val : ℚ)
  let b₂ := putPair b₁ (pos+1) z.previous
  let b₃ := putPair b₂ (pos+3) z.current
  have crossWidth := width_mono (G.dotv j (LLLCache.first i) (Nat.lt_succ_self _)) wd.le
  have dp := Kern.dotB (a := a.grid) (E bg) 0 s.n (s.toStatic.basisView (j := j) jv)
    (s.toStatic.starView (j := first i) iv) s.toStatic.ratioAt (col B j) (rationalGS B (LLLCache.first i))
    (fun _ => rfl) (by intro x; simp [a,Gram.stage,Gram.Data.grid]) (fun x => G.basis x j) (G.gs (LLLCache.first i))
    (gramRoom j.val j.isLt lim).1 (gramRoom (LLLCache.first i).val (LLLCache.first i).isLt lim).2 wd.dot crossWidth
  have dotRun : TPath T X (dot 0 (Gram.basisCol 16) (Gram.gsCol 18) Gram.ratioCell)
      ((Gram.layout p m d hp bg).store h a.grid) ((Gram.layout p m d hp bg).store h mid.grid) := by
    simpa only [Gram.updateRatio,mid,z,j,row] using TPath.ofB dp
  have hx := (E bg).hX
  have jW : Rational.Width (j.val : ℚ) X := ⟨by simpa using bits_nat ((Nat.size_le_size (j.isLt.le.trans dT)).trans hx),
    by simpa using bits_le (z := 1) (by decide) (by have := (E bg).hT; omega) hx⟩
  have save := cacheWriteB hp bg s sep mid i.val iv 23 0 (by simpa using s.tag) _ (by omega) hx jW
  have tagStep := cacheTagB (Gram.layout p m d hp bg) h mid.grid (i := j.val) jv (E bg).hT (j.isLt.le.trans dT) hx
  have tagRun : TPath T X tag ((Gram.layout p m d hp bg).store h mid.grid) ((Gram.layout p m d hp b₁).store h mid.grid) := by
    simpa only [tag,b₁,pos,Nat.add_zero] using TPath.ofB (tagStep.seq save)
  have a₂ := cacheFieldB hp b₁ s sep mid i.val iv (s.toStatic.sqAt (j := first i) iv)
    (q := z.previous) (by simp [mid,a,z,row,Gram.stage,Gram.Data.grid]) 24 1 s.old (by omega) (E b₁)
    (width_mono (G.sq (LLLCache.first i)) wd.le)
  have a₃ := cacheFieldB hp b₂ s sep mid i.val iv (s.toStatic.sqAt (j := j) jv)
    (q := z.current) (by simp [mid,a,z,j,row,Gram.stage,Gram.Data.grid]) 25 3 s.newSq (by omega) (E b₂)
    (width_mono (G.sq j) wd.le)
  have a₄ := cacheFieldB hp b₃ s sep mid i.val iv s.toStatic.ratioAt (q := z.cross) rfl 26 5 s.cross
    (by omega) (E b₃) crossWidth
  refine (dotRun.seq (tagRun.seq (TPath.ofB (a₂.seq (a₃.seq a₄))))).weaken ?_
  apply Gram.grid_le
  intro k q hk; cases k <;> simp_all [mid,a,Gram.stage,Gram.Data.grid]

/-- Bounded counter with a changing background for the seven-word cache rows. -/
theorem cacheCounterT {T X K} (c : Counter) (l : Layout K) (bg : ℕ → Store) (h : Headers) (a : Grid K)
    (n : ℕ) (body : Text) (len : h c.length=some (n : ℤ)) (free : Gram.Free c h)
    (hi : 257 ≤ T) (nT : n ≤ T) (hx : T.size ≤ X)
    (step : ∀ i : Fin n, TPath T X body ((l.withBG (bg i)).store (c.env h n i) a)
      ((l.withBG (bg (i.val+1))).store (c.env h n i) a)) :
    TPath T X (c.code body) ((l.withBG (bg 0)).store h a) ((l.withBG (bg n)).store h a) := by
  let s (i : ℕ) := (l.withBG (bg i)).store (c.env h n i) a
  let loop := Named.Stmt.whilePos c.left.reg (.seq body (block c.tick))
  have go (k j : ℕ) (eq : j+k=n) : TPath T X loop (s j) (s n) := by
    induction k generalizing j with
    | zero =>
      obtain rfl : j=n := by omega
      exact TPath.done _ ((l.withBG _).publicStore _ _) 0 (by simp [s,Counter.env]) (by decide) hi
        (bits_le (le_refl _) (by omega) hx)
    | succ k ih =>
      have hj : j<n := by omega
      have f := step ⟨j,hj⟩
      have g := counterTickB (l.withBG (bg (j+1))) c h a len hj hi nT hx
      exact TPath.more ((n-j : ℕ) : ℤ) (by simp [s,Counter.env]) (by omega) ((l.withBG _).publicStore _ _)
        (f.seq (TPath.ofB g)) (ih (j+1) (by omega)) hi (bits_le (by omega) (by omega) hx)
  have init := counterInitB (l.withBG (bg 0)) c h a n len hi nT hx
  refine ((TPath.ofB init).seq (go n 0 (by simp))).weaken ?_
  simp only [s,Counter.env,Layout.setPort]
  apply (Included.add (s := (l.withBG (bg n)).store h a) (i := c.index.reg.val) (n : ℤ) (by simpa using free.1)).trans
  apply Included.add
  have ne : c.left.reg.val≠c.index.reg.val := fun e => c.ir (Port.reg_inj.mp e).symm
  simp [Put,ne,free.2]

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
