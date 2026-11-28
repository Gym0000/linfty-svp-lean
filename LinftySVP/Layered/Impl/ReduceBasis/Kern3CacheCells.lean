import LinftySVP.Layered.Impl.ReduceBasis.Kern3Address

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26
open LLLCache

/-- Keep the reference postcondition once the operands of the actual straight block fit. -/
theorem blockOfRef {T X : ℕ} {ops : Ops} {s u : Store} (ref : Nonempty (Path (block ops) s u))
    (ok : Ready ops s) (hT : 0 < T) (bd : BlockBd T X ops s) : BPath T X (block ops) s u ops.length :=
  recoverB ref (ofBlock (u := outBlock ops s) ok hT bd (fun _ _ hz => hz)) (fun _ _ hz => hz)

theorem cacheSuccB {T X K} (l : Layout K) (h : Headers) (g : Grid K) {i : ℕ} (read : h 18=some (i : ℤ))
    (top : 257 ≤ T) (it : i ≤ T) (hX : T.size ≤ X) :
    BPath T X (block (succOps 18 16)) (l.store h g) (l.store (Function.update h 16 (some ((i+1 : ℕ) : ℤ))) g) 2 := by
  apply blockOfRef (succPath l h g 18 16 i read) _ (by omega)
  · simp [succOps,BlockBd,after,access,access.bin,word,Put,show (Port.reg 18).val ≠ 130 by decide,read]; bd_close
  · simp [succOps,Ready,Access.ready,after,access,access.bin,Named.Op.lower,bank,word,Put,show (Port.reg 18).val ≠ 130 by decide,read]

theorem cacheTagB {T X K} (l : Layout K) (h : Headers) (g : Grid K) {i : ℕ} (read : h 16=some (i : ℤ))
    (top : 257 ≤ T) (it : i ≤ T) (hX : T.size ≤ X) :
    BPath T X (block (wordPair 16)) (l.store h g) (putPair (l.store h g) 10 (i : ℚ)) 3 := by
  have ref := wordPairPath l h g 16 (i : ℤ) read
  rw [Int.cast_natCast] at ref
  apply blockOfRef ⟨ref⟩ _ (by omega)
  · simp [wordPair,BlockBd,after,access,access.bin,word,Put,show (Port.reg 16).val ≠ 130 by decide,read]; bd_close
  · simp [wordPair,Ready,Access.ready,after,access,access.bin,Named.Op.lower,bank,word,Put,show (Port.reg 16).val ≠ 130 by decide,read]

theorem cacheWriteB {T X p m d base h} (hp : 257 < p) (bg : Store) (s : LLLCache.Static p m d base h)
    (sep : Gram.limit p m d ≤ base) (a : Gram.Data m d) (i : ℕ) (iv : h 18=some (i : ℤ))
    (port : Port) (off : ℕ) (atBase : h port=some ((base+off : ℕ) : ℤ)) (q : ℚ)
    (cap : base+7*i+off+2 ≤ T) (hX : T.size ≤ X) (qw : Rational.Width q X) :
    BPath T X (block (savePair (dest port) 10 11)) (putPair ((Gram.layout p m d hp bg).store h a.grid) 10 q)
      ((Gram.layout p m d hp (putPair bg (base+7*i+off) q)).store h a.grid) 8 := by
  let l := Gram.layout p m d hp bg
  let mem := putPair (l.store h a.grid) 10 q
  have lo := (outside hp base sep).1
  have hdr (b : Port) : mem b.reg.val=h b := by
    have high := b.high
    simp [mem,putPair,Put,show b.reg.val≠10 by omega,show b.reg.val≠10+1 by omega]
  have head : (dest port).header mem := by simp [dest,Entry.header,hdr,atBase,s.seven,s.zero,iv]
  have ptr : (dest port).address mem=((base+7*i+off : ℕ) : ℤ) := by
    simp [dest,Entry.address,word,hdr,atBase,s.seven,s.zero,iv]; ring
  obtain ⟨ok,_⟩ := (dest port).save q _ head ptr (by omega) (pair_known (l.store h a.grid) 10 q)
  apply blockOfRef ⟨LLLCache.write hp bg s sep a i iv port off atBase q⟩ ok (by omega)
  exact saveBd (dest port) (base+off) 7 i 0 10 11 q.num q.den ((hdr _).trans atBase) ((hdr _).trans s.seven)
    ((hdr _).trans iv) ((hdr _).trans s.zero) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) hX
    (pair_known (l.store h a.grid) 10 q).1 (pair_known (l.store h a.grid) 10 q).2 qw.num qw.den

theorem cacheFieldB {T X p m d base h} (hp : 257 < p) (bg : Store) (s : LLLCache.Static p m d base h)
    (sep : Gram.limit p m d ≤ base) (a : Gram.Data m d) (i : ℕ) (iv : h 18=some (i : ℤ))
    {e k} (src : AtCell (Gram.layout p m d hp bg) h e k) {q : ℚ} (v : a.grid k=some q)
    (port : Port) (off : ℕ) (ptr : h port=some ((base+off : ℕ) : ℤ)) (cap : base+7*i+off+2 ≤ T)
    (E : Env T X (Gram.layout p m d hp bg) h) (qw : Rational.Width q X) :
    BPath T X (copy e (dest port)) ((Gram.layout p m d hp bg).store h a.grid)
      ((Gram.layout p m d hp (putPair bg (base+7*i+off) q)).store h a.grid) 16 :=
  (fetchB E src v qw).seq (cacheWriteB hp bg s sep a i iv port off ptr q cap E.hX qw)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
