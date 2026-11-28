import LinftySVP.Layered.Impl.ReduceBasis.KernPrefix
import LinftySVP.Layered.Impl.ReduceBasis.SlideBlockCaller

/-! The block projection kernel `SlideBlock.arrayCode` (GS table of the
input and one projected column per block column) with an explicit budget,
and its run in the public window. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 MV
open Gram (Data Free)
open SlideMemory (Slice Known reg field)

theorem liftLeftB {T X S : ℕ} {K J : Type} {t : Text} {h h' : Headers} {a a' : Grid K} (l : Layout K) (r : Layout J)
    (sep : ∀ k j, l.addr k+1 < r.addr j) (b : Grid J)
    (family : ∀ bg, BPath T X t ((l.withBG bg).store h a) ((l.withBG bg).store h' a') S) :
    BPath T X t ((l.banks r sep).store h (Sum.elim a b)) ((l.banks r sep).store h' (Sum.elim a' b)) S := by
  rw [l.banks_external,l.banks_external]; exact family _

/-- One block column: the residual of the projection (or zero) is written. -/
def fillSteps (m d W : ℕ) := 1+(1+(3+(projSteps m d W+loopSteps m 16)))
/-- The whole block body for `len` columns. -/
def blockBodySteps (m d len W : ℕ) := gramSteps m d W+loopSteps len (fillSteps m d W)
def blockSteps (m d len W : ℕ) := 12+blockBodySteps m d len W

variable {T X W p m d start len : ℕ} {hp : 257<p} {bg : Store} {h : Headers}
local notation "L" => SlideBlock.layout p m d len hp bg

theorem blockWriteB (E : Env T X L h) (s : SlideBlock.Static p m d start len h) (g : Data m d)
    (t : Grid (Fin m × Fin len)) (j : Fin len) (f : Point m) (valid : Bool) (outCol : h 26=some (j.val : ℤ))
    (free : Free Gram.rows h) (mT : m ≤ T)
    (read : valid=true → ∀ r, g.residual r=some (f r)) (zero : valid=false → f=0)
    (wf : ∀ r, Rational.Width (f r) X) :
    BRow T X L h (Gram.rows.code (SlideBlock.writeCell valid)) (Sum.elim g.grid t)
      (Sum.elim g.grid (SlideBlock.rowsStage t j f m)) (loopSteps m 16) := by
  have loop := counterB Gram.rows L h (fun k => Sum.elim g.grid (SlideBlock.rowsStage t j f k)) m
    (SlideBlock.writeCell valid) 16 s.n free.1 free.2 E.hT mT E.hX
  apply (by simpa only [SlideBlock.rows_zero] using loop : _ → _)
  intro r
  let S := Sum.elim g.grid (SlideBlock.rowsStage t j f r.val)
  let sh := s.counter Gram.rows (by decide) (by decide) m r.val
  have E' := E.counter Gram.rows mT r.isLt.le
  have ix := Gram.row_index h m r
  have cj : Gram.rows.env h m r.val 26=some (j.val : ℤ) := by simp [Gram.rows,Counter.env,outCol]
  let out := SlideBlock.targetAt (hp := hp) (bg := bg) sh r j ix cj
  rw [← SlideBlock.rows_step,← SlideBlock.patch]
  cases valid with
  | false =>
    have e : f r=0 := congrFun (zero rfl) r
    rw [e]; exact (literalB (a := S) E' out 0 (bits_le le_rfl (by omega) E.hX)).mono (by norm_num)
  | true =>
    let src := (sh.toStatic.resAt (hp := hp) (bg := fun _ => none) ix).left
      (SlideBlock.extra p m d len hp bg) (SlideBlock.separated hp bg)
    exact copyB (a := S) E' src out (read rfl r) (wf r)

theorem blockGramEnv (E : Env T X L h) (rest : Store) : Env T X (Gram.layout p m d hp rest) h :=
  ⟨E.head,fun k => E.lay (.inl k),E.hT,E.hX⟩

theorem blockColumnB (E : Env T X L (SlideBlock.headers p m d start len)) (wd : Widths m W X) (B : Mat m d)
    (j : Fin len) (G : GramWidth B W) (lim : Gram.limit p m d ≤ T) (mT : m ≤ T) (dT : d ≤ T)
    (sT : start+len ≤ T) (lT : len ≤ T) :
    let H := SlideBlock.cols.env (SlideBlock.headers p m d start len) len j.val
    let g := Gram.stage B d
    let A := C5.block B start len
    BRow T X L H SlideBlock.fillCol (Sum.elim g.grid (SlideBlock.stage A j.val))
      (Sum.elim g.grid (SlideBlock.stage A (j.val+1))) (fillSteps m d W) := by
  intro H g A
  let t := SlideBlock.stage A j.val
  let H' := Function.update H (16 : Port) (some ((start+j.val : ℕ) : ℤ))
  have s : SlideBlock.Static p m d start len H :=
    (SlideBlock.initial p m d start len).counter SlideBlock.cols (by decide) (by decide) len j.val
  have EH : Env T X L H := E.counter SlideBlock.cols lT j.isLt.le
  have EH' : Env T X L H' := EH.set 16 (start+j.val) (by omega)
  have cj : H 26=some (j.val : ℤ) := by simp [H,SlideBlock.cols,Counter.env]
  have st : SlideBlock.Static p m d start len H' := by
    constructor
    · constructor <;> rfl
    all_goals rfl
  have src : H' 16=some ((start+j.val : ℕ) : ℤ) := Function.update_self ..
  have ok : defined [.add 16 22 26] H := by simp [defined,Arith.ready,s.beginAt,cj]
  have hX := E.hX
  have setup := arithB (T := T) (X := X) L (Sum.elim g.grid t) E.hT [.add 16 22 26] H ok
    (by simp [ArithBd,s.beginAt,cj]; bd_close)
  have setup' : BPath T X (ArrayKernel.arithmetic [.add 16 22 26]) ((L).store H (Sum.elim g.grid t))
      ((L).store H' (Sum.elim g.grid t)) 1 := by
    simpa [H',result,Arith.update,Arith.dst,Arith.val,s.beginAt,cj] using setup
  have fresh : H 16=none := by simp [H,SlideBlock.cols,Counter.env,SlideBlock.headers,Gram.headers]
  suffices body : BPath T X (testLess 16 1 SlideBlock.inside SlideBlock.outside) ((L).store H' (Sum.elim g.grid t))
      ((L).store H' (Sum.elim g.grid (SlideBlock.stage A (j.val+1)))) (1+(3+(projSteps m d W+loopSteps m 16))) by
    refine (setup'.seq body).weaken ?_
    rw [(L).setPort]; exact Included.add _ (by simpa using fresh)
  apply testLessB L H' _ 16 1 _ _ src st.rank E.hT (bits_le (by omega) (by omega) hX) (bits_le (by omega) (by omega) hX)
    (bits_neg_le (T := T) (by rw [abs_le]; constructor <;> omega) hX)
  · intro lt
    have good : start+j.val<d := by exact_mod_cast lt
    let i : Fin d := ⟨_,good⟩
    let f := col A j
    let g' := {g with residual := fun r => some (f r)}
    have go (rest : Store) : BRow T X (Gram.layout p m d hp rest) H' (Gram.projection Gram.cutoff) g.grid g'.grid
        (projSteps m start W) := by
      have eq : f=Gram.projectedPrefix g.basis (col g.basis i) start := Gram.projected_block B start len j good
      dsimp only [g']
      rw [eq]
      exact projectionB (W := W) (blockGramEnv EH' rest) wd st.toStatic g i start (by omega) Gram.cutoff rfl rfl
        st.beginAt src ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (by intro k _ r; simp [g,Gram.stage])
        (by intro k _; simp [g,Gram.stage]) G (by dsimp [i]; omega) lim mT (by omega)
    have proj := liftLeftB (Gram.layout p m d hp) (SlideBlock.extra p m d len hp bg) (SlideBlock.separated hp bg) t go
    have write := blockWriteB EH' st g' t j f true cj ⟨rfl,rfl⟩ (by omega) (fun _ _ => rfl) (by intro h; cases h)
      (fun r => by
        have eq : f=Gram.projectedPrefix g.basis (col g.basis i) start := Gram.projected_block B start len j good
        rw [eq]; exact width_mono (G.resid i start (by dsimp [i]; omega) r) wd.le)
    refine ((proj.seq write).weaken ?_).mono ?_
    · rw [← SlideBlock.rows_full A j]
      apply Gram.grid_le
      intro key z hz; rcases key with k|k
      · cases k <;> first | exact hz | contradiction
      · exact hz
    · have := Nat.add_le_add_right (show projSteps m start W ≤ projSteps m d W by
        unfold projSteps; have := loopSteps_mono (n := start) (n' := d) (S := coefSteps m W+axpySteps m W)
          (S' := coefSteps m W+axpySteps m W) (by omega) le_rfl; omega) (loopSteps m 16)
      omega
  · intro le
    have bad : ¬start+j.val<d := by exact_mod_cast le
    have zero : col A j=0 := by funext r; simp [A,col,C5.block,bad]
    rw [← SlideBlock.rows_full A j]
    exact (blockWriteB EH' st g t j (col A j) false cj ⟨rfl,rfl⟩ (by omega) (by intro h; cases h) (fun _ => zero)
      (fun r => by rw [zero]; exact ⟨by simpa using bits_le (z := 0) le_rfl (by omega) hX,
        by simpa using bits_le (z := 1) (by norm_num) (by have := E.hT; omega) hX⟩)).mono (by omega)

theorem blockHeadOK (lim : SlideBlock.limit p m d len ≤ T) (sT : start ≤ T) (lT : 2*len ≤ T) :
    HeadOK T (SlideBlock.headers p m d start len) := by
  intro q z hz
  unfold SlideBlock.limit SlideBlock.target Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at lim
  unfold SlideBlock.headers Gram.headers at hz
  split at hz <;> (try split at hz) <;> simp only [Option.some.injEq,reduceCtorEq] at hz <;> subst hz <;>
    refine ⟨_,rfl,?_⟩ <;>
    (try simp only [SlideBlock.target,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]) <;> omega

theorem blockEnv (lim : SlideBlock.limit p m d len ≤ T) (sT : start ≤ T) (lT : 2*len ≤ T) (hT : 257 ≤ T)
    (hX : T.size ≤ X) : Env T X L (SlideBlock.headers p m d start len) := by
  refine ⟨blockHeadOK lim sT lT,?_,hT,hX⟩
  have before : p ≤ SlideBlock.target p m d := by
    dsimp [SlideBlock.target,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  rintro (k|⟨i,j⟩)
  · have b := (SizePass.bounds (m := m) (d := d) hp bg (.inl k)).2
    have : SizePass.limit p m d=SizePass.limit p m d := rfl
    change (Gram.layout p m d hp).addr k+2 ≤ T
    have e : (SizePass.layout p m d hp bg).addr (.inl k)=(Gram.layout p m d hp).addr k := rfl
    rw [e] at b
    unfold SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC at b
    have gl : (Gram.layout p m d hp).addr k+1 < Gram.limit p m d := by
      cases k with
      | basis r j | star r j =>
        have bound := Nat.mul_le_mul_right d (Nat.succ_le_of_lt r.isLt)
        rw [Nat.succ_mul] at bound; have := j.isLt
        simp [Gram.layout,Gram.offset,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
      | _ => simp [Gram.layout,Gram.offset,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
    unfold SlideBlock.limit SlideBlock.target at lim; omega
  · have b := Nat.mul_le_mul_right len (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at b; have := j.isLt
    change SlideBlock.target p m d+2*(i.val*len+j.val)+2 ≤ T
    unfold SlideBlock.limit at lim; omega

theorem blockBodyB (E : Env T X L (SlideBlock.headers p m d start len)) (wd : Widths m W X) (B : Mat m d)
    (G : GramWidth B W) (lim : Gram.limit p m d ≤ T) (mT : m ≤ T) (dT : d ≤ T) (sT : start+len ≤ T)
    (lT : len ≤ T) :
    BRow T X L (SlideBlock.headers p m d start len) SlideBlock.code (SlideBlock.input B)
      (SlideBlock.output B start len) (blockBodySteps m d len W) := by
  let H := SlideBlock.headers p m d start len
  let t := SlideBlock.stage (C5.block B start len) 0
  have s := SlideBlock.initial p m d start len
  have gs (rest : Store) : BRow T X (Gram.layout p m d hp rest) H Gram.code (Gram.Data.start B).grid
      (Gram.stage B d).grid (gramSteps m d W) := by
    rw [show Gram.Data.start B=Gram.stage B 0 by simp [Gram.Data.start,Gram.stage]]
    exact tableB (blockGramEnv E rest) wd s.toStatic B ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ G lim mT dT
  have first := liftLeftB (Gram.layout p m d hp) (SlideBlock.extra p m d len hp bg) (SlideBlock.separated hp bg) t gs
  have loop := counterB SlideBlock.cols L H
    (fun k => Sum.elim (Gram.stage B d).grid (SlideBlock.stage (C5.block B start len) k)) len SlideBlock.fillCol
    (fillSteps m d W) s.count rfl rfl E.hT lT E.hX (fun j => blockColumnB E wd B j G lim mT dT sT lT)
  exact first.seq loop

theorem blockPrepareB {K : Type} (l : Layout K) (gr : Grid K) (hpp : 257<p) (lim : SlideBlock.limit p m d len ≤ T)
    (sT : start ≤ T) (lT : 2*len ≤ T) (hX : T.size ≤ X) :
    BPath T X (ArrayKernel.arithmetic SlideBlock.descriptorOps) (l.store (SlideBlock.basicHeaders p m d start len) gr)
      (l.store (SlideBlock.headers p m d start len) gr) 12 := by
  have hT : 257 ≤ T := by
    unfold SlideBlock.limit SlideBlock.target Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at lim
    omega
  let h := SlideBlock.basicHeaders p m d start len
  have ok : defined SlideBlock.descriptorOps h := by
    simp [h,SlideBlock.basicHeaders,SlideBlock.descriptorOps,defined,Arith.ready,Arith.update,Arith.dst,
      Function.update_apply]
  have l1 : ((m : ℤ)*(2*(d : ℤ)))=2*((m*d : ℕ) : ℤ) := by push_cast; ring
  have l3 : ((m : ℤ)*2)=2*(m : ℤ) := by ring
  have l4 : ((len : ℤ)*2)=2*(len : ℤ) := by ring
  have bd : ArithBd X SlideBlock.descriptorOps h := by
    unfold SlideBlock.limit SlideBlock.target Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at lim
    simp [h,SlideBlock.descriptorOps,ArithBd,Arith.update,Arith.dst,Arith.val,SlideBlock.basicHeaders,
      Function.update_apply]
    bd_close
  have f := arithB (T := T) (X := X) l gr hT SlideBlock.descriptorOps h ok bd
  refine (f.weaken (headers_inc l gr ?_)).mono (by simp [SlideBlock.descriptorOps])
  intro b z hz
  fin_cases b <;> simp [SlideBlock.headers,Gram.headers] at hz <;> subst z
  all_goals simp [result,SlideBlock.descriptorOps,Arith.update,Arith.val,Arith.dst,h,SlideBlock.basicHeaders,
    SlideBlock.target,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG] <;> ring

/-- The block kernel `SlideBlock.arrayCode` in the public window, in the exact
form of `SlideMemory.blockRegs`, with explicit count `blockSteps m d len W`. -/
theorem blockRegsP (w : Window) {m d : ℕ} (B : Mat m d) (start len p W : ℕ) (hp : 257<p)
    (wd : Widths m W (w.env 0).width) (G : GramWidth B W) (lim : SlideBlock.limit p m d len ≤ w.hi)
    (sT : start+len ≤ w.hi) (lT : 2*len ≤ w.hi) :
    Top.PRule w SlideBlock.arrayCode (SlideBlock.owned p m d len)
      [reg 160 m,reg 161 d,reg 164 p,reg 182 start,reg 183 len,SlideMemory.basis p B]
      [reg 184 (SlideBlock.target p m d),SlideMemory.basis (SlideBlock.target p m d) (C5.block B start len)]
      (blockSteps m d len W) := by
  intro u pre
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at pre
  obtain ⟨h160,h161,h164,h182,h183,hb⟩ := pre
  let l := SlideBlock.layout p m d len hp (fun _ => none)
  let h := SlideBlock.basicHeaders p m d start len
  let h' := SlideBlock.headers p m d start len
  let f := SlideBlock.arrayPath hp B start len
  have src : Represents (l.store h (SlideBlock.input B)) u := by
    apply SlideArray.entry l h _ u
    · intro i z hit
      fin_cases i <;> simp [h,SlideBlock.basicHeaders] at hit <;> subst z
      exacts [h160,h161,h164,h182,h183]
    · rintro (k|k) q hit
      · cases k with
        | basis r j =>
          obtain rfl : B r j=q := Option.some.inj hit
          exact SlideWire.toPairs B p u hb r j
        | _ => contradiction
      · contradiction
  have hX := window_bits w
  have unf := lim
  unfold SlideBlock.limit SlideBlock.target Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at unf
  have limG : Gram.limit p m d ≤ w.hi := by
    unfold SlideBlock.limit SlideBlock.target at lim; omega
  have E := blockEnv (T := w.hi) (X := (w.env 0).width) (hp := hp) (bg := fun _ => none) (start := start)
    lim (by omega) lT (by omega) hX
  have body := blockBodyB E wd B G limG (by omega) (by omega) sT (by omega)
  have prep := blockPrepareB (T := w.hi) (X := (w.env 0).width) (start := start) l (SlideBlock.input B) hp lim
    (by omega) lT hX
  have bp : BPath w.hi (w.env 0).width SlideBlock.arrayCode ((l.withBG (fun _ => none)).store h (SlideBlock.input B))
      ((l.withBG (fun _ => none)).store h' (SlideBlock.output B start len)) (blockSteps m d len W) := prep.seq body
  obtain ⟨v,k,st,bd,fr,out⟩ := boundedFrame2 l (SlideBlock.cover hp _) f bp w le_rfl le_rfl u src
  let result := SlideBlock.output B start len
  refine ⟨v,k,st,bd,fr,?_⟩
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds,
    SlideMemory.basis_holds]
  refine ⟨out _ _ ((l.port h' result 24).trans rfl),SlideWire.fromPairs _ _ _ ?_⟩
  intro i c
  have isValue : result (.inr (i,c))=some (C5.block B start len i c) := by
    simp [result,SlideBlock.output,SlideBlock.stage]
  obtain ⟨n,den⟩ := l.known h' isValue
  exact ⟨out _ _ n,out _ _ den⟩

theorem basicRegsP (w : Window) (fp m d p : ℕ) (hf : 257<fp) (room : fp+11<w.hi) (vm : m<w.hi) (vd : d<w.hi)
    (vp : p<w.hi) :
    Top.PRule w (SlideWorkspace.basic 0 1 11) SlideDescriptors.bank [reg 3 fp,field fp 0 m,field fp 1 d,field fp 11 p]
      [reg 160 m,reg 161 d,reg 164 p] 9 := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds] at h
  obtain ⟨v,k,st,bk,fr,out⟩ := basicP w fp m d p hf room vm vd vp u h
  refine ⟨v,k,st,bk,fr,?_⟩
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds]
  exact out

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· slide_block_reads); (· intro i h; slide_block_bounds)))
/-- `SlideMemory.blockFrame` (the `project` transaction) in the public window.
The two plane copies are the `copyMat` rules of `Top.copyPlaneP`, taken as
inputs with their counts `F₁`, `F₂`; everything else is proved here. -/
theorem blockFrameP (w : Window) {m d : ℕ} (B : Mat m d) (fp p src dst bs ss ls os start len W F₁ F₂ : ℕ)
    (hf : 257<fp) (frameEnd : fp+96 ≤ p) (fromB : SlideMemory.Buffer fp p src (2*(m*d)))
    (toB : SlideMemory.Buffer fp p dst (2*(m*len))) (hb : bs<42) (hs : ss<42) (hl : ls<42) (ho : os<42)
    (copyIn : Top.PRule w (SlideMatrices.copyMat 0 1 bs 11) (SlideMemory.copyWrites fp p (2*(m*d)))
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp bs src,field fp 11 p,SlideMemory.basis src B]
      [SlideMemory.basis p B] F₁)
    (copyOut : Top.PRule w (SlideMatrices.copyMat 0 ls 42 os) (SlideMemory.copyWrites fp dst (2*(m*len)))
      [reg 3 fp,field fp 0 m,field fp ls len,field fp 42 (SlideBlock.target p m d),field fp os dst,
        SlideMemory.basis (SlideBlock.target p m d) (C5.block B start len)]
      [SlideMemory.basis dst (C5.block B start len)] F₂)
    (wd : Widths m W (w.env 0).width) (G : GramWidth B W) (lim : SlideBlock.limit p m d len < w.hi)
    (sT : start+len < w.hi) (lT : 2*len ≤ w.hi) :
    Top.PRule w (SlideMatrices.blockMatrix 0 1 bs ss ls os) (SlideMemory.blockArea fp p m d len dst)
      [reg 3 fp,field fp 0 m,field fp 1 d,field fp bs src,field fp ss start,field fp ls len,
        field fp os dst,field fp 11 p,SlideMemory.basis src B]
      [SlideMemory.basis dst (C5.block B start len)]
      (F₁+(9+(3+(3+(blockSteps m d len W+(3+(F₂+0))))))) := by
  have srcHi := fromB.high
  have dstHi := toB.high
  have srcEnd := fromB.ending
  have dstEnd := toB.ending
  have srcFrame := fromB.separated
  change src+2*(m*d) ≤ fp ∨ fp+96 ≤ src at srcFrame
  let target := SlideBlock.target p m d
  have room : p+2*(m*d) ≤ target := by
    dsimp [target,SlideBlock.target,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have unf := lim
  unfold SlideBlock.limit SlideBlock.target Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at unf
  have tl : target+2*(m*len) < w.hi := lim
  have mm : m ≤ m*d ∨ d=0 := by rcases d with _|d <;> simp [Nat.le_mul_of_pos_right]
  apply Top.beginP
  adv copyIn
  adv (basicRegsP w fp m d p hf (by omega) (by omega) (by omega) (by omega))
  adv (Top.loadP w fp ss start 182 hf (by omega) (by omega))
  adv (Top.loadP w fp ls len 183 hf (by omega) (by omega))
  adv (blockRegsP w B start len p W (by omega) wd G lim.le sT.le lT)
  adv (Top.storeP w fp 42 target 184 (by decide) hf (by omega) (by omega))
  adv copyOut
  exact Top.finishP (by slide_block_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern
