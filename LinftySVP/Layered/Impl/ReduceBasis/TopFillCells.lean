import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeCoreV2

/-! Address-only environments for volume: the scalar headers 30 and above
are arithmetic data and do not impose a bound on the physical heap. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillArray
open Algorithm Structured Kit ArrayKernel C5 Kern

structure Env {K : Type} (T X : ℕ) (l : Layout K) (h : Headers) : Prop where
  head : ∀ p z, p.val < 30 → h p=some z → ∃ n : ℕ, z=n ∧ n≤T
  lay : ∀ k, l.addr k+2≤T
  hT : 257≤T
  hX : T.size≤X

def Low (e : Entry) : Prop := e.base.val<30 ∧ e.stride.val<30 ∧ e.row.val<30 ∧ e.col.val<30
instance (e : Entry) : Decidable (Low e) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem Env.ofEnv {T X K} {l : Layout K} {h : Headers} (E : Kern.Env T X l h) : Env T X l h :=
  ⟨fun p z _ hz => E.head p z hz,E.lay,E.hT,E.hX⟩

theorem Env.set {T X K} {l : Layout K} {h : Headers} (E : Env T X l h)
    (p : Port) (n : ℕ) (hn : n≤T) : Env T X l (Function.update h p (some (n:ℤ))) := by
  refine ⟨?_,E.lay,E.hT,E.hX⟩
  intro q z small hit
  by_cases eq : q=p
  · subst q; simp only [Function.update_self,Option.some.injEq] at hit
    exact ⟨n,hit.symm,hn⟩
  · exact E.head q z small (by simpa [Function.update_of_ne eq] using hit)

theorem Env.data {T X K} {l : Layout K} {h : Headers} (E : Env T X l h)
    (p : Port) (large : 30≤p.val) (z : ℤ) : Env T X l (Function.update h p (some z)) := by
  refine ⟨?_,E.lay,E.hT,E.hX⟩
  intro q v small hit
  have ne : q≠p := by intro eq; subst q; omega
  exact E.head q v small (by simpa [Function.update_of_ne ne] using hit)

theorem Env.counter {T X K} {l : Layout K} {h : Headers} (E : Env T X l h)
    (c : Counter) {n i : ℕ} (hn : n≤T) (hi : i≤n) : Env T X l (c.env h n i) :=
  (E.set c.index i (by omega)).set c.left (n-i) (by omega)

theorem cellVals {T X K} {l : Layout K} {h : Headers} {e : Entry} {k : K}
    (v : AtCell l h e k) (E : Env T X l h) (low : Low e) :
    ∃ b st r c : ℕ, h e.base=some (b:ℤ) ∧ h e.stride=some (st:ℤ) ∧
      h e.row=some (r:ℤ) ∧ h e.col=some (c:ℤ) ∧ b+(r*st+2*c)=l.addr k ∧ r≤T ∧ st≤T := by
  obtain ⟨zb,eb⟩ := Option.isSome_iff_exists.mp v.base
  obtain ⟨zs,es⟩ := Option.isSome_iff_exists.mp v.stride
  obtain ⟨zr,er⟩ := Option.isSome_iff_exists.mp v.row
  obtain ⟨zc,ec⟩ := Option.isSome_iff_exists.mp v.col
  obtain ⟨b,rfl,-⟩ := E.head _ _ low.1 eb
  obtain ⟨st,rfl,hs⟩ := E.head _ _ low.2.1 es
  obtain ⟨r,rfl,hr⟩ := E.head _ _ low.2.2.1 er
  obtain ⟨c,rfl,-⟩ := E.head _ _ low.2.2.2 ec
  have idx := v.index
  simp only [eb,es,er,ec,Option.getD_some] at idx
  exact ⟨b,st,r,c,eb,es,er,ec,by exact_mod_cast idx,hr,hs⟩

theorem fetchB {T X : ℕ} {K} {l : Layout K} {h : Headers} {a : Grid K} {e : Entry} {k : K}
    (E : Env T X l h) (v : AtCell l h e k) {q : ℚ} (hq : a k=some q) (wq : Rational.Width q X) (low : Low e) :
    BPath T X (block (loadPair e 10 11)) (l.store h a) (putPair (l.store h a) 10 q) 8 := by
  obtain ⟨b,st,r,c,eb,es,er,ec,idx,hr,hs⟩ := cellVals v E low
  have lk := E.lay k; have ak := l.above k
  obtain ⟨ok,out⟩ := e.load q (l.addr k) (v.header a) (v.pointer a) (l.above k) (l.known h hq) 10 11
    (by decide) (by decide)
  have hn := (l.known h hq).1; have hd := (l.known h hq).2
  have bd : BlockBd T X (loadPair e 10 11) (l.store h a) :=
    loadBd e b st r c 10 11 q.num q.den (by simp [eb]) (by simp [es]) (by simp [er]) (by simp [ec])
      (by decide) (by decide) (by omega) (by omega) hr hs E.hX (by rw [idx]; exact hn) (by rw [idx]; exact hd)
      wq.num wq.den
  refine ⟨(blockPath _ _ ok).weaken ?_,(block_bd (by omega) _ _ ok bd).mono (by simp [loadPair,Entry.pointer])⟩
  rw [out]
  exact ((prep_includes e (l.publicStore h a 130 (by decide)) (l.publicStore h a 131 (by decide))).put _ _).put _ _

theorem writeB {T X : ℕ} {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K} {e : Entry} {k : K}
    (E : Env T X l h) (v : AtCell l h e k) (q : ℚ) (wq : Rational.Width q X) (low : Low e) :
    BPath T X (block (savePair e 10 11)) (putPair (l.store h a) 10 q) (l.store h (Function.update a k (some q))) 8 := by
  obtain ⟨b,st,r,c,eb,es,er,ec,idx,hr,hs⟩ := cellVals v E low
  have lk := E.lay k; have ak := l.above k
  let s := l.store h a
  have pub := l.publicStore h a
  have inc := public_pair pub 10 q (by decide) (by decide)
  obtain ⟨head',addr⟩ := header_lift (v.header a) inc
  obtain ⟨ok,out⟩ := e.save q (l.addr k) head' (addr.trans (v.pointer a)) (l.above k) (pair_known s 10 q)
  have port (p : Port) : putPair s 10 q p.reg.val=h p := by
    have := p.high
    simp [putPair,Put,s,show p.reg.val≠10 by omega,show p.reg.val≠10+1 by omega]
  have bd : BlockBd T X (savePair e 10 11) (putPair s 10 q) :=
    saveBd e b st r c 10 11 q.num q.den ((port _).trans eb) ((port _).trans es) ((port _).trans er)
      ((port _).trans ec) (by decide) (by decide) (by omega) (by omega) hr hs E.hX (by simp [putPair,Put])
      (by simp [putPair,Put]) wq.num wq.den
  refine ⟨(blockPath _ _ ok).weaken ?_,(block_bd (by omega) _ _ ok bd).mono (by simp [savePair,Entry.pointer])⟩
  rw [out,l.set]
  apply Included.pair
  apply inc.trans (prep_includes e ?_ ?_)
  · simp [putPair,Put,s,pub 130 (by decide)]
  · simp [putPair,Put,s,pub 131 (by decide)]

theorem binaryB {T X W : ℕ} {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K} {x y z : Entry}
    {i j k : K} (E : Env T X l h) (op : Rational.Kind) (vx : AtCell l h x i) (vy : AtCell l h y j)
    (vz : AtCell l h z k) {f g : ℚ} (fx : a i=some f) (gy : a j=some g) (wf : Rational.Width f W)
    (wg : Rational.Width g W) (wr : Rational.Width (op.value f g) X) (hW : 2*W+1 ≤ X) (lx : Low x) (ly : Low y) (lz : Low z) :
    BRow T X l h (binary op x y z) a (Function.update a k (some (op.value f g))) (92+60*W) := by
  have wX : W ≤ X := by omega
  let s := l.store h a
  have pub := l.publicStore h a
  let u := putPair s 10 f
  have inc := public_pair pub 10 f (by decide) (by decide)
  obtain ⟨b,st,r,c,eb,es,er,ec,idx,hr,hs⟩ := cellVals vy E ly
  have lj := E.lay j; have aj := l.above j
  obtain ⟨hy,ey⟩ := header_lift (vy.header a) inc
  obtain ⟨yn,yd⟩ := l.known h gy
  obtain ⟨ok,out⟩ := y.load g (l.addr j) hy (ey.trans (vy.pointer a)) (l.above j) ⟨inc _ _ yn,inc _ _ yd⟩ 12 13
    (by decide) (by decide)
  have port (p : Port) : u p.reg.val=h p := by
    have := p.high
    simp [u,putPair,Put,s,show p.reg.val≠10 by omega,show p.reg.val≠10+1 by omega]
  have bdR : BlockBd T X (loadPair y 12 13) u :=
    loadBd y b st r c 12 13 g.num g.den ((port _).trans eb) ((port _).trans es) ((port _).trans er)
      ((port _).trans ec) (by decide) (by decide) (by omega) (by omega) hr hs E.hX
      (by rw [idx]; exact inc _ _ yn) (by rw [idx]; exact inc _ _ yd) (wg.num.trans wX) (wg.den.trans wX)
  have right : BPath T X (block (loadPair y 12 13)) u (putPair u 12 g) 8 := by
    refine ⟨(blockPath _ _ ok).weaken ?_,(block_bd (by have := E.hT; omega) _ _ ok bdR).mono
      (by simp [loadPair,Entry.pointer])⟩
    rw [out]
    exact ((prep_includes y (by simp [u,putPair,Put,s,pub 130 (by decide)])
      (by simp [u,putPair,Put,s,pub 131 (by decide)])).put _ _).put _ _
  have lhs : Known (putPair u 12 g) 10 f := by simp [Known,u,putPair,Put]
  have opB : BPath T X (Rational.code op) (putPair u 12 g) (putPair (finish (putPair u 12 g)) 10 (op.value f g))
      (68+60*W) := ⟨rational op f g lhs (pair_known u 12 g),rational_bd op f g _ _ wf wg E.hT hW⟩
  have clean : finish (putPair u 12 g)=s := by
    funext n
    by_cases hn : n∈temps
    · simp [finish,hn,pub _ hn,s]
    · have ex (i : ℕ) (hi : i∈temps) : n≠i := fun eq => hn (eq ▸ hi)
      simp [finish,hn,u,putPair,Put,ex 10 (by decide),ex 11 (by decide),ex 12 (by decide),ex 13 (by decide)]
  have last : BPath T X (block (savePair z 10 11)) (putPair (finish (putPair u 12 g)) 10 (op.value f g))
      (l.store h (Function.update a k (some (op.value f g)))) 8 := by
    rw [clean]; exact writeB E vz _ wr lz
  exact ((fetchB E vx fx (width_mono wf wX) lx).seq (right.seq (opB.seq last))).mono (by omega)

theorem literalB {T X : ℕ} {K} [DecidableEq K] {l : Layout K} {h : Headers} {a : Grid K} {e : Entry} {k : K}
    (E : Env T X l h) (dst : AtCell l h e k) (z : ℤ) (wz : bits z ≤ X) (low : Low e) :
    BRow T X l h (literal z e) a (Function.update a k (some (z : ℚ))) 10 := by
  have hX := E.hX; have hT := E.hT
  let s := l.store h a
  have ok : Ready [.const 10 z,.const 11 1] s := by simp [Ready,Access.ready,access,Named.Op.lower,bank]
  have eq : outBlock [.const 10 z,.const 11 1] s=putPair s 10 (z : ℚ) := by simp [outBlock,after,access,putPair]
  have first : BPath T X (block [.const 10 z,.const 11 1]) s (putPair s 10 (z : ℚ)) 2 := by
    refine ofBlock ok (by omega) ?_ (by rw [eq]; exact fun _ _ h => h)
    simp [BlockBd,access,after]
    bd_close
  have w1 : Rational.Width (z : ℚ) X := ⟨by simpa using wz,by simpa using bits_le (z := 1) (by norm_num) (by omega) hX⟩
  exact (first.seq (writeB E dst (z : ℚ) w1 low)).mono (by norm_num)

theorem scaleB {K} [DecidableEq K] {T X W : ℕ} {l : Layout K} {h : Headers} {a : Grid K} {e f i j}
    (E : Env T X l h) (src : AtCell l h e i) (dst : AtCell l h f j) (factor : Port)
    (q : ℚ) (z : ℤ) (read : a i=some q) (reg : h factor=some z) (wq : Rational.Width q W)
    (wz : Rational.Width (z:ℚ) W) (wr : Rational.Width (q*(z:ℚ)) X) (wide : 2*W+1≤X) (le : Low e) (lf : Low f) :
    BRow T X l h (LLL.scaleCell e f factor) a (Function.update a j (some (q*(z:ℚ)))) (87+60*W) := by
  let s := l.store h a
  let u := putPair s 10 q
  let b : Ops := [.const 130 0,.add 12 factor.reg 130,.const 13 1]
  have high := factor.high
  have diff : factor.reg.val≠10 ∧ factor.reg.val≠11 ∧ factor.reg.val≠130 := by omega
  have ok : Ready b u := by
    simp [b,Ready,Named.Op.lower,bank,Access.ready,after,access,access.bin,Put,word,u,putPair,s,reg,diff]
  have zr : bits z≤X := by have e := wz.num; rw [Rat.num_intCast] at e; omega
  have hT := E.hT
  have add : BPath T X (block b) u (putPair u 12 (z:ℚ)) 3 := by
    apply ofBlock ok (by omega)
    · simp [b,BlockBd,after,access,access.bin,word,u,putPair,s,reg,diff,Put]
      have lt := factor.reg.isLt
      have hX := E.hX
      bd_close
    · have sub := Included.add (s := u) 0 (show u 130=none by simp [u,putPair,Put,s,l.publicStore h a 130 (by decide)])
      simpa [Included,b,outBlock,after,access,access.bin,putPair,word,Put,u,s,reg,diff] using (sub.put 12 z).put 13 1
  have lhs : ArrayKernel.Known (putPair u 12 (z:ℚ)) 10 q := by simp [ArrayKernel.Known,u,putPair,Put]
  let raw := rational .mul q (z:ℚ) lhs (pair_known u 12 (z:ℚ))
  let next := putPair (finish (putPair u 12 (z:ℚ))) 10 (q*(z:ℚ))
  have multiply : BPath T X (Rational.code .mul) (putPair u 12 (z:ℚ)) next (68+60*W) :=
    ⟨raw,rational_bd .mul q _ _ _ wq wz E.hT wide⟩
  have clean : finish (putPair u 12 (z:ℚ))=s := by
    funext k; by_cases hot : k∈temps
    · simp [finish,hot,s,l.publicStore h a k hot]
    · have ne (i : ℕ) (hit : i∈temps) : k≠i := fun eq => hot (eq ▸ hit)
      simp [finish,hot,u,putPair,Put,ne 10 (by decide),ne 11 (by decide),ne 12 (by decide),ne 13 (by decide)]
  have write : BPath T X (block (savePair f 10 11)) next (l.store h (Function.update a j (some (q*(z:ℚ))))) 8 := by
    dsimp only [next]; rw [clean]; exact writeB E dst _ wr lf
  exact ((fetchB E src read (width_mono wq (by omega)) le).seq (add.seq (multiply.seq write))).mono (by omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top.FillArray
