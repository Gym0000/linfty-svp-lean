import LinftySVP.Layered.Impl.ReduceBasis.KernDualColumn
import LinftySVP.Layered.Impl.ReduceBasis.Kern2LLLBill

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 Kern SlideDual
open private SlideDual.emitPath from LinftySVP.Layered.Impl.ReduceBasis.SlideDual

private theorem indexB {T X K n} (l : Layout K) (h : Headers) (a : Grid K) (rev : Bool)
    (len src dst : Port) (i : Fin n) (bound : h len=some (n : ℤ)) (ix : h src=some (i.val : ℤ))
    (hT : 257 ≤ T) (nT : n ≤ T) (hX : T.size ≤ X) :
    BPath T X (block (indexOps rev len src dst)) (l.store h a)
      (l.store (Function.update h dst (some ((source rev i).val : ℤ))) a) 3 := by
  cases rev with
  | false =>
    exact (Kern2.moveB l h a (Included.refl _) src.reg dst _ ((l.port h a src).trans ix)
      (by have := src.high; omega) hT (bits_le (by positivity) (by omega) hX)).mono (by decide)
  | true =>
    let os := indexOps true len src dst
    have ok : Ready os (l.store h a) := by
      simp [os,indexOps,Ready,access,access.bin,Access.ready,after,Put,word,Named.Op.lower,bank,bound,ix]
    have bd : BlockBd T X os (l.store h a) := by
      have := len.reg.isLt; have := src.reg.isLt; have := dst.reg.isLt
      simp [os,indexOps,BlockBd,access,access.bin,after,Put,word,bound,ix]
      bd_close
    have run := ofBlock ok (by omega : 0<T) bd (Included.refl _)
    exact Kern2.recoverB (indexPath l h a true len src dst i bound ix) run (Included.refl _)

private theorem storeB {T X K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K} {s d i j}
    (E : Env T X l h) (num : Bool) (src : AtCell l h s i) (dst : AtCell l h d j) (q : ℚ)
    (hq : a i=some q) (wq : Rational.Width q X) :
    BRow T X l h (storeValue num s d) a (Function.update a j (some (takeValue num q))) 17 := by
  cases num with
  | false => exact (copyB E src dst hq wq).mono (by decide)
  | true =>
    let t := l.store h a
    let os : Ops := [.const 11 1]
    have one := bits_le (z := 1) (by decide) (by have := E.hT; omega) E.hX
    have mid : BPath T X (block os) (putPair t 10 q) (putPair t 10 (q.num : ℚ)) 1 := by
      apply ofBlock (by simp [os,Ready,Access.ready,access,Named.Op.lower,bank]) (by have := E.hT; omega)
      · have := E.hT; simpa [os,BlockBd,access] using And.intro (show 11<T by omega) one
      · simp [os,outBlock,after,access,putPair,Put,Function.update_idem]
    have wnum : Rational.Width (q.num : ℚ) X := ⟨by simpa using wq.num,by simpa using one⟩
    exact (fetchB E src hq wq).seq (mid.seq (writeB E dst _ wnum))

private theorem saveB {T X p m d cut h} {hp : 257<p} {bg : Store}
    (E : Env T X (SizePass.layout p m d hp bg) h) (s : SizePass.Static p m d cut h)
    (g : Gram.Data m d) (t : SizePass.Tables m d) (v : Point m) (j : Fin d) (num : Bool)
    (cj : h 24=some (j.val : ℤ)) (free : Gram.Free Gram.rows h) (fresh : h 22=none)
    (input : ∀ r, g.residual r=some (v r)) (mT : m ≤ T) (wide : ∀ r, Rational.Width (v r) X) :
    let f := fun r => takeValue num (v (source num r))
    BRow T X (SizePass.layout p m d hp bg) h (save num) (SizePass.image g t)
      (SizePass.image g {t with output := Function.update t.output j (fun r => some (f r))}) (loopSteps m 20) := by
  intro f
  let l := SizePass.layout p m d hp bg
  let state (k : ℕ) := {t with output := Function.update t.output j (Gram.partialVec (t.output j) f k)}
  have loop := counterB Gram.rows l h (fun k => SizePass.image g (state k)) m (saveCell num) 20
    s.n free.1 free.2 E.hT mT E.hX
  apply (by simpa [state,save] using loop : _ → _)
  intro r
  let hh := Gram.rows.env h m r.val
  let rr := source num r
  let hh' := Function.update hh (22 : Port) (some (rr.val : ℤ))
  have st := s.counter Gram.rows (by decide) (by decide) m r.val
  have sx := keepStatic st 22 (by decide) (rr.val : ℤ)
  have ix : hh 20=some (r.val : ℤ) := Gram.row_index h m r
  have pre := indexB l hh (SizePass.image g (state r.val)) num 0 20 22 r st.n ix E.hT mT E.hX
  have read : AtCell l hh' (Gram.elem Gram.resCol 22) (.inl (.residual rr)) :=
    (sx.toStatic.resAt (hp := hp) (bg := fun _ => none) (by simp)).left
      (SizePass.extra p m d hp bg) (SizePass.separated hp bg)
  have out := sx.outputAt (hp := hp) (bg := bg) (a := 20) (b := 24) (i := r) (j := j)
    (by simpa [hh'] using ix) (by simp [Gram.rows,Counter.env,cj])
  have copy := storeB (a := SizePass.image g (state r.val))
    ((E.counter Gram.rows mT r.isLt.le).set 22 rr.val (rr.isLt.le.trans mT)) num read out _ (input rr) (wide rr)
  have body : BRow T X l hh (saveCell num) (SizePass.image g (state r.val))
      (Function.update (SizePass.image g (state r.val)) (.inr (.output r j)) (some (takeValue num (v rr)))) 20 := by
    apply (pre.seq copy).weaken
    rw [l.setPort]
    exact Included.add _ (by simp [hh,Gram.rows,Counter.env,fresh])
  simpa [SizePass.updateOutput,state,Gram.partial_step,Function.update_idem,rr,f] using body

private theorem emitB {T X W p m d} (hp : 257<p) (bg : Store) (B : Mat m d) (rev num : Bool)
    (D : DualWidths B W X) (mT : m ≤ T) (dT : d ≤ T) (lim : Gram.limit p m d ≤ T)
    (E : Env T X (SizePass.layout p m d hp bg) (SizePass.headers p m d 0)) (j : Fin d) :
    let h := outputCols.env (SizePass.headers p m d 0) d j.val
    let A := resultMatrix B rev num
    BRow T X (SizePass.layout p m d hp bg) h (emit rev num)
      (SizePass.image (Gram.stage B d) (table A j.val)) (SizePass.image (Gram.stage B d) (table A (j.val+1)))
      (3+(columnSteps m d W+loopSteps m 20)) := by
  intro h A
  let l := SizePass.layout p m d hp bg
  let i := source rev j
  let t := table A j.val
  have cj : h 24=some (j.val : ℤ) := by simp [h,outputCols,Counter.env]
  have s := (SizePass.Static.initial p m d 0).counter outputCols (by decide) (by decide) d j.val
  have st := keepStatic s 16 (by decide) (i.val : ℤ)
  have head := (E.counter outputCols dT j.isLt.le).set 16 i.val (i.isLt.le.trans dT)
  have init := indexB l h (SizePass.image (Gram.stage B d) t) rev 1 24 16 j s.rank cj E.hT dT E.hX
  have compute := liftB bg t (fun rest =>
    columnB (head.gram rest) st.toStatic B i D mT dT lim (by simp) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩)
  have write := saveB head st (workVec B (col (dual B) i)) t (col (dual B) i) j num
    (by simpa using cj) ⟨rfl,rfl⟩ rfl (fun _ => rfl) mT (fun r => D.save r i)
  exact Kern2.recoverB (SlideDual.emitPath hp bg B rev num j) (init.seq (compute.seq write)) (Included.refl _)

theorem dualT {p m d T X W} (hp : 257<p) (B : Mat m d) (rev num : Bool) (D : DualWidths B W X)
    (lim : LLL.limit p m d ≤ T) (mT : m ≤ T) (hX : T.size ≤ X) (bg : Store) :
    let l := SizePass.layout p m d hp bg
    Kern2.TPath T X (code rev num) (l.store (LLL.basicHeaders p m d) (inputGrid B))
      (l.store (SizePass.headers p m d 0) (outputGrid B (resultMatrix B rev num))) := by
  intro l
  let h := SizePass.headers p m d 0
  let A := resultMatrix B rev num
  have s := SizePass.Static.initial p m d 0
  have slim : SizePass.limit p m d ≤ T := by unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase at lim; omega
  have glim : Gram.limit p m d ≤ T := by unfold SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC at slim; omega
  have dT : d ≤ T := by unfold Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS at glim; omega
  have env := sizeEnv (cut := 0) hp bg slim (Nat.zero_le _) hX
  have prep : BPath T X LLL.prepare (l.store (LLL.basicHeaders p m d) (inputGrid B)) (l.store h (inputGrid B)) 30 := by
    apply (prepareB l (inputGrid B) p m d hp lim hX).weaken (headers_inc _ _ ?_)
    intro b z hz
    fin_cases b <;> first | exact hz | contradiction
  have gram : BRow T X l h Gram.code (inputGrid B) (SizePass.image (Gram.stage B d) (table A 0)) (gramSteps m d W) := by
    change BRow T X l h Gram.code (SizePass.image (Gram.Data.start B) (table A 0)) _ _
    apply liftB bg (table A 0)
    intro rest
    rw [show Gram.Data.start B=Gram.stage B 0 by simp [Gram.Data.start,Gram.stage]]
    exact tableB (env.gram rest) D.arithmetic s.toStatic B ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ D.gram glim mT dT
  have go := counterB outputCols l h (fun k => SizePass.image (Gram.stage B d) (table A k)) d
    (emit rev num) _ s.rank rfl rfl env.hT dT hX (emitB hp bg B rev num D mT dT glim env)
  exact Kern2.TPath.ofB (prep.seq (gram.seq go))

/-- Public dense dual with an arbitrary certified operand width and the existing array fee. -/
theorem dualP (w : Window) {m d W} (B : Mat m d) (rev num : Bool) (p : ℕ) (hp : 257<p)
    (full : FullColRank B) (lim : LLL.limit p m d ≤ w.hi) (mT : m ≤ w.hi)
    (D : DualWidths B W (w.env 0).width) : DualRule w B rev num p :=
  dualP_of_T w B rev num p hp full (dualT hp B rev num D lim mT (window_bits w) (fun _ => none))

end LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
