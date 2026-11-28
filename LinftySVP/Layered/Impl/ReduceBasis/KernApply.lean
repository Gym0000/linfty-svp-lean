import LinftySVP.Layered.Impl.ReduceBasis.KernBlock
import LinftySVP.Layered.Impl.ReduceBasis.SlideMatrixApply

/-! The dense product `SlideApply.code` (B·U, one dot product per output
entry) with an explicit budget, and `SlideMemory.applyFrame` (the `apply`
transaction) in the public window. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 MV
open SlideMemory (Slice Known reg field)
open private LLL.bounds from LinftySVP.Layered.Impl.ReduceBasis.LLLContract

theorem tabulateB {T X S : ℕ} {K : Type} {m d : ℕ} [DecidableEq K] (v : Plane K m d) (l : Layout K) (h : Headers)
    (cols rows : Counter) (old : Grid K) (y : Fin m → Fin d → ℚ) (body : Text) (dc : h cols.length=some (d : ℤ))
    (cf : h cols.index=none ∧ h cols.left=none)
    (rh : ∀ j : Fin d, let a := cols.env h d j.val
      a rows.length=some (m : ℤ) ∧ a rows.index=none ∧ a rows.left=none)
    (hT : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T) (hX : T.size ≤ X)
    (cell : ∀ (j : Fin d) (r : Fin m),
      let g := v.paint old y (ordinal r j)
      BRow T X l (rows.env (cols.env h d j.val) m r.val) body g (Function.update g (v.key r j) (some (y r j))) S) :
    BRow T X l h (cols.code (rows.code body)) old (v.paint old y (d*m)) (loopSteps d (loopSteps m S)) := by
  have outer := counterB cols l h (fun i => v.paint old y (i*m)) d (rows.code body) (loopSteps m S) dc cf.1 cf.2
    hT dT hX
  apply (by simpa [v.start] using outer : _ → _)
  intro j
  obtain ⟨dim,ef,eg⟩ := rh j
  rw [Nat.add_mul,Nat.one_mul]
  apply (counterB rows l _ (fun i => v.paint old y (j.val*m+i)) m body S dim ef eg hT mT hX)
  intro r
  have z := cell j r
  dsimp only at z
  rw [v.step old y r j] at z
  simpa only [ordinal,Nat.add_assoc] using z

def applySteps (m d W : ℕ) := loopSteps d (loopSteps m (2+dotSteps d W))

theorem lllHeadOK {T p m d : ℕ} (hd : 0<d) (lim : LLL.limit p m d ≤ T) : HeadOK T (LLL.headers p m d) := by
  intro q z hz
  unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC
    Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at lim
  unfold LLL.headers SizePass.headers Gram.headers at hz
  split at hz <;> (try split at hz) <;> (try split at hz) <;> simp only [Option.some.injEq,reduceCtorEq] at hz <;>
    subst hz <;> refine ⟨_,rfl,?_⟩ <;>
    (try simp only [LLL.cacheBase,LLL.vBase,LLL.uBase,SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC,
      Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]) <;> omega

variable {T X W p m d : ℕ} {hp : 257<p} {bg : Store} {h : Headers}
local notation "L" => LLL.layout p m d hp bg

theorem lllEnv (hd : 0<d) (lim : LLL.limit p m d ≤ T) (hX : T.size ≤ X) : Env T X L (LLL.headers p m d) := by
  have u := lim
  unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC
    Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at u
  exact ⟨lllHeadOK hd lim,fun k => by have := (LLL.bounds hp bg k).2; omega,by omega,hX⟩

theorem applyCellB (E : Env T X L h) (s : LLL.Static p m d h) (g : Grid (LLL.Key m d)) (B : Mat m d)
    (U : Change d) (r : Fin m) (j : Fin d) (row : h 20=some (r.val : ℤ)) (colJ : h 16=some (j.val : ℤ))
    (fresh : h 30=none ∧ h 31=none)
    (left : ∀ k, g (.inl (.inl (.basis r k)))=some (B r k))
    (right : ∀ k, g (.inr (.current k j))=some (U k j : ℚ))
    (wb : ∀ k, Rational.Width (B r k) W) (wu : ∀ k, Rational.Width (U k j : ℚ) W) (hD : 1+d*(2*W+1) ≤ X)
    (wr : Rational.Width (applyChange B U r j) X) (lim : LLL.limit p m d ≤ T) :
    BRow T X L h SlideApply.cell g (Function.update g (.inl (.inr (.output r j))) (some (applyChange B U r j)))
      (2+dotSteps d W) := by
  have hX := E.hX
  have unf := lim
  unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC
    Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at unf
  have rd : r.val*d+d ≤ m*d := by
    have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt r.isLt); rw [Nat.succ_mul] at this; omega
  have jd : j.val*d+d ≤ d*d := by
    have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt j.isLt); rw [Nat.succ_mul] at this; omega
  let hh := result SlideApply.offsets h
  have eq30 : hh 30=some ((r.val*d : ℕ) : ℤ) := by
    simp [hh,SlideApply.offsets,result,Arith.update,Arith.val,Arith.dst,row,s.rank]
  have eq31 : hh 31=some ((j.val*d : ℕ) : ℤ) := by
    simp [hh,SlideApply.offsets,result,Arith.update,Arith.val,Arith.dst,colJ,s.rank]
  have hform : hh=Function.update (Function.update h 30 (some ((r.val*d : ℕ) : ℤ))) 31 (some ((j.val*d : ℕ) : ℤ)) := by
    simp [hh,SlideApply.offsets,result,Arith.update,Arith.val,Arith.dst,row,s.rank,colJ]
  have E' : Env T X L hh := by
    rw [hform]; exact (E.set 30 _ (by omega)).set 31 _ (by omega)
  have same : LLL.Agrees h hh := by
    intro b hb
    have n : b≠30 := by rintro rfl; rcases hb with h|h|h <;> contradiction
    have n' : b≠31 := by rintro rfl; rcases hb with h|h|h <;> contradiction
    simp [hh,SlideApply.offsets,result,Arith.update,Arith.dst,n,n']
  have st := s.move same
  have lcol : AtColumn L hh SlideApply.bRow ⟨p+2*(r.val*d),2⟩
      (fun k : Fin d => .inl (.inl (.basis r k))) := by
    refine ⟨by simp [SlideApply.bRow,st.basis],st.two,by simp [SlideApply.bRow,eq30],?_,by dsimp; omega,?_⟩
    · simp [SlideApply.bRow,st.basis,eq30]
    · intro k; simp [LLL.layout,SizePass.layout,Layout.banks,Gram.layout,Gram.offset,DotProduct.View.atIndex]; ring
  have rcol : AtColumn L hh SlideApply.uColumn ⟨LLL.uBase p m d+2*(j.val*d),2⟩
      (fun k : Fin d => .inr (.current k j)) := by
    refine ⟨by simp [SlideApply.uColumn,st.u],st.two,by simp [SlideApply.uColumn,eq31],?_,?_,?_⟩
    · simp [SlideApply.uColumn,st.u,eq31]
    · dsimp [LLL.uBase,SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC,
        Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
    · intro k; simp [LLL.layout,Layout.banks,LLL.auxLayout,LLL.auxIndex,DotProduct.View.atIndex]; ring
  have ri : hh 20=some (r.val : ℤ) := by simp [hh,SlideApply.offsets,result,Arith.update,Arith.dst,row]
  have cj : hh 16=some (j.val : ℤ) := by simp [hh,SlideApply.offsets,result,Arith.update,Arith.dst,colJ]
  let dest := (st.toSize.outputAt (hp := hp) (bg := fun _ => none) ri cj).left
    (LLL.auxLayout p m d hp bg) (LLL.separated hp bg)
  have jl := j.isLt; have rl := r.isLt
  have tv : p+2*(r.val*d)+d*2+2 ≤ T := by omega
  have tu : LLL.uBase p m d+2*(j.val*d)+d*2+2 ≤ T := by
    unfold LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC Gram.limit Gram.baseT
      Gram.baseQ Gram.baseV Gram.baseS Gram.baseG; omega
  have call := dotB (a := g) (W := W) E' 1 st.rank lcol rcol dest (B r) (fun k => (U k j : ℚ)) left right wb wu
    tv tu hD wr
  have prep := arithB (T := T) (X := X) L g E.hT SlideApply.offsets h
    (by simp [SlideApply.offsets,defined,Arith.ready,Arith.dst,Arith.update,row,colJ,s.rank])
    (by simp [SlideApply.offsets,ArithBd,Arith.update,Arith.dst,Arith.val,row,colJ,s.rank,Function.update_apply]
        bd_close)
  refine ((prep.seq call).weaken ?_).mono (by simp [SlideApply.offsets,dotSteps])
  apply headers_inc
  intro b z hx
  have n : b≠30 := by rintro rfl; rw [fresh.1] at hx; contradiction
  have n' : b≠31 := by rintro rfl; rw [fresh.2] at hx; contradiction
  simpa [hh,SlideApply.offsets,result,Arith.update,Arith.dst,n,n'] using hx

theorem applyCodeB (E : Env T X L h) (s : LLL.Static p m d h) (a : LLL.StateData m d) (U : Change d)
    (data : ∀ i j, a.u i j=some (U i j : ℚ)) (fc : Gram.Free Gram.cols h)
    (fr : Gram.Free Gram.rows h) (fresh : h 30=none ∧ h 31=none)
    (wb : ∀ r k, Rational.Width (a.gram.basis r k) W) (wu : ∀ k j, Rational.Width (U k j : ℚ) W)
    (hD : 1+d*(2*W+1) ≤ X) (wr : ∀ r j, Rational.Width (applyChange a.gram.basis U r j) X)
    (lim : LLL.limit p m d ≤ T) :
    BRow T X L h SlideApply.code a.grid
      {a with tables := {a.tables with output := fun j r => some (applyChange a.gram.basis U r j)}}.grid
      (applySteps m d W) := by
  have unf := lim
  unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC
    Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at unf
  rw [← SlideApply.paint]
  let plane := SlideApply.outputPlane m d
  apply tabulateB plane L h Gram.cols Gram.rows a.grid (applyChange a.gram.basis U) SlideApply.cell s.rank fc
    ?_ E.hT (by omega) (by omega) E.hX
  · intro j r g
    have st := (s.counter Gram.cols (by decide) (by decide) (by decide) (by decide) d j.val).counter
      Gram.rows (by decide) (by decide) (by decide) (by decide) m r.val
    have E' := (E.counter Gram.cols (by omega) j.isLt.le).counter Gram.rows (by omega) r.isLt.le
    apply applyCellB E' st g a.gram.basis U r j (Gram.row_index _ _ _) (by simp [Gram.cols,Gram.rows,Counter.env])
      (by simpa [Gram.cols,Gram.rows,Counter.env] using fresh)
    · intro k
      rw [show g (.inl (.inl (.basis r k)))=_ from plane.off _ _ _ _ (by intros; simp [plane,SlideApply.outputPlane])]
      rfl
    · intro k
      rw [show g (.inr (.current k j))=_ from plane.off _ _ _ _ (by intros; simp [plane,SlideApply.outputPlane])]
      exact data k j
    · exact fun k => wb r k
    · exact fun k => wu k j
    · exact hD
    · exact wr r j
    · exact lim
  · intro j; obtain ⟨f,g⟩ := fr
    simpa [Gram.rows,Gram.cols,Counter.env,s.n] using And.intro s.n ⟨f,g⟩

/-- `SlideApply.code` in the public window (the in-arena B·U product). -/
theorem applyKernelP (w : Window) {m d : ℕ} (B : Mat m d) (U : Change d) (p W : ℕ) (hp : 257<p) (hd : 0<d)
    (wB : ∀ r k, Rational.Width (B r k) W) (wU : ∀ k j, Rational.Width (U k j : ℚ) W)
    (hD : 1+d*(2*W+1) ≤ (w.env 0).width) (wA : ∀ r j, Rational.Width (applyChange B U r j) (w.env 0).width)
    (lim : LLL.limit p m d ≤ w.hi) :
    Top.PFrag w SlideApply.code (LLL.owned p m d)
      (fun u => SlideDescriptors.Described p m d u ∧ SlideInstall.Data (SlideWire.word B) p u ∧
        SlideInstall.Data (SlideWire.word (SlideWire.changeGrid U)) (LLL.uBase p m d) u)
      (SlideInstall.Data (SlideWire.word (applyChange B U)) (SizePass.baseR p m d)) (applySteps m d W) := by
  intro u pre
  let l := LLL.layout p m d hp (fun _ => none)
  let h := LLL.headers p m d
  let f := SlideApply.preparedPath hp B U
  have readB := SlideWire.toPairs _ _ _ pre.2.1
  have readU := SlideWire.toPairs _ _ _ pre.2.2
  have src : Represents (l.store h (LLL.initialData B U).grid) u := by
    apply SlideArray.entry l h _ u pre.1
    intro k q hit
    rcases k with (k|k)|k
    · cases k with
      | basis i j => obtain rfl : B i j=q := Option.some.inj hit; exact readB i j
      | _ => contradiction
    · cases k <;> simp [LLL.initialData,LLL.StateData.grid,SizePass.image,SizePass.stage,SizePass.Tables.grid] at hit
    · cases k with
      | current i j => obtain rfl : (U i j : ℚ)=q := Option.some.inj hit; exact readU j i
      | _ => contradiction
  have E := lllEnv (T := w.hi) (X := (w.env 0).width) (hp := hp) (bg := fun _ => none) hd lim (window_bits w)
  have bp := applyCodeB (W := W) E (LLL.Shape.initial p m d).static (LLL.initialData B U) U (fun _ _ => rfl)
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ wB wU hD wA lim
  obtain ⟨v,j,st,bd,fr,out⟩ := boundedFrame2 l (LLL.cover hp _) f bp w le_rfl le_rfl u src
  refine ⟨v,j,st,bd,fr,SlideWire.fromPairs _ _ _ ?_⟩
  intro r c
  let key : LLL.Key m d := .inl (.inr (.output r c))
  have pair := l.known h (a := (SlideApply.resultData B U).grid) (k := key) (x := applyChange B U r c) rfl
  have loc : l.addr key=SizePass.baseR p m d+2*(r.val*d+c.val) := by
    simp [l,key,LLL.layout,SizePass.layout,Layout.banks,SizePass.extra,SizePass.offset,SizePass.baseR,SizePass.baseU]
    ring
  rw [←loc]
  exact ⟨out _ _ pair.1,out _ _ pair.2⟩

/-- The descriptor prefix for an `m × d` workspace (39 instructions). -/
theorem descP (w : Window) (fp m d p : ℕ) (hf : 257<fp) (hp : 257<p) (room : fp+11<w.hi)
    (lim : LLL.limit p m d ≤ w.hi) :
    Top.PFrag w (SlideWorkspace.layout 0 1 11) SlideDescriptors.bank
      (fun u => u 3=(fp : ℤ) ∧ u (fp+0)=(m : ℤ) ∧ u (fp+1)=(d : ℤ) ∧ u (fp+11)=(p : ℤ))
      (SlideDescriptors.Described p m d) 39 := by
  have unf := lim
  unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC
    Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at unf
  exact (basicP w fp m d p hf room (by omega) (by omega) (by omega)).seq (prepareP w p m d hp lim)

theorem applyLayoutP (w : Window) (fp m d p : ℕ) (hf : 257<fp) (hp : 257<p) (room : fp+11<w.hi)
    (lim : LLL.limit p m d ≤ w.hi) :
    Top.PRule w (SlideWorkspace.layout 0 1 11) SlideDescriptors.bank (SlideMemory.params fp 0 1 11 m d p)
      [reg 194 (LLL.uBase p m d),reg 173 (SizePass.baseR p m d)] 39 := by
  intro u h
  simp only [SlideMemory.params,SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,
    SlideMemory.scalar_holds] at h
  obtain ⟨v,k,st,bk,fr,out⟩ := descP w fp m d p hf hp room lim u h
  refine ⟨v,k,st,bk,fr,?_⟩
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds]
  exact ⟨out 34 _ rfl,out 13 _ rfl⟩

/-- `applyKernel` (prefix and product) in the public window. -/
theorem applyKernelSeqP (w : Window) {m d : ℕ} (B : Mat m d) (U : Change d) (fp p W : ℕ) (hf : 257<fp) (hp : 257<p)
    (hd : 0<d) (wB : ∀ r k, Rational.Width (B r k) W) (wU : ∀ k j, Rational.Width (U k j : ℚ) W)
    (hD : 1+d*(2*W+1) ≤ (w.env 0).width) (wA : ∀ r j, Rational.Width (applyChange B U r j) (w.env 0).width)
    (room : fp+11<w.hi) (lim : LLL.limit p m d ≤ w.hi) :
    Top.PRule w (seqs [SlideWorkspace.layout 0 1 11,SlideApply.code]) (LLL.owned p m d)
      (SlideMemory.params fp 0 1 11 m d p ++ [SlideMemory.basis p B,SlideMemory.change (LLL.uBase p m d) U])
      [SlideMemory.basis (SizePass.baseR p m d) (applyChange B U)] (39+(applySteps m d W+0)) := by
  have uh : p ≤ LLL.uBase p m d := by
    simp [LLL.uBase,SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC,
      Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  intro u h
  simp only [SlideMemory.params,List.cons_append,List.nil_append,SlideMemory.known_cons,SlideMemory.known_nil,
    and_true,reg,field,SlideMemory.scalar_holds,SlideMemory.basis_holds] at h
  obtain ⟨h3,h0,h1,h11,hb,hu⟩ := h
  obtain ⟨v,k,st,bk,fr,out⟩ := descP w fp m d p hf hp room lim u ⟨h3,h0,h1,h11⟩
  have keepB : SlideInstall.Data (SlideWire.word B) p v := by
    apply SlideWire.fromPairs
    intro i j; have old := (SlideWire.toPairs _ _ _ hb) i j
    exact ⟨(fr _ (by simp [SlideDescriptors.bank]; omega)).trans old.num,
      (fr _ (by simp [SlideDescriptors.bank]; omega)).trans old.den⟩
  have keepU : SlideInstall.Data (SlideWire.word (SlideWire.changeGrid U)) (LLL.uBase p m d) v := by
    apply SlideWire.fromPairs
    intro i j; have old := (SlideWire.toPairs _ _ _ hu) i j
    exact ⟨(fr _ (by simp [SlideDescriptors.bank]; omega)).trans old.num,
      (fr _ (by simp [SlideDescriptors.bank]; omega)).trans old.den⟩
  obtain ⟨z,j,sz,bj,fz,oz⟩ := applyKernelP w B U p W hp hd wB wU hD wA lim v ⟨out,keepB,keepU⟩
  have own : SlideDescriptors.bank ⊆ LLL.owned p m d := by
    intro x hx; simp [SlideDescriptors.bank,LLL.owned] at hx ⊢; omega
  refine ⟨z,k+(j+0),st.seq (sz.seq (Steps.skip w z)),by omega,(fr.mono own).trans fz,?_⟩
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,SlideMemory.basis_holds]
  exact oz

theorem advanceListP' {w : Window} {ts : List Text} {rest : Text} {D E : Finset ℕ} {needs outputs : List Slice}
    {j : SlideMemory.Journal} {Q : Memory → Prop} {f g : ℕ} (r : Top.PRule w (seqs ts) D needs outputs f)
    (read : SlideMemory.Journal.Reads j needs) (inc : D ⊆ E)
    (next : Top.PFrag w rest E (SlideMemory.Journal.At (j.write D outputs)) Q g) :
    Top.PFrag w (SlideLink.before ts rest) E j.At Q (f+g) := by
  intro u h
  obtain ⟨v,i,s,bi,fr,out⟩ := r u (SlideMemory.Journal.read h read)
  obtain ⟨z,k,t',bk,fz,hz⟩ := next v (SlideMemory.Journal.record h fr out)
  exact ⟨z,i+k,SlideLink.steps ts rest (s.seq t'),Nat.add_le_add bi bk,(fr.mono inc).trans fz,hz⟩

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· slide_reads); (· intro i h; slide_intervals)))
/-- `SlideMemory.applyFrame` (the `apply` transaction) in the public window.
The three plane copies are the `copyMat` rules of `Top.copyPlaneP`, taken as
inputs with their counts; both descriptor prefixes, the two pointer stores
and the product kernel are proved here. -/
theorem applyFrameP (w : Window) {m d : ℕ} (a : SlideMemory.MatrixRoom m d) (bs us os : ℕ)
    (hb : bs<42) (hu : us<42) (ho : os<42) (B : Mat m d) (U : Change d) (W F₁ F₂ F₃ : ℕ)
    (copyIn : Top.PRule w (SlideMatrices.copyMat 0 1 bs 11) (SlideMemory.copyWrites a.fp a.p (2*(m*d)))
      [reg 3 a.fp,field a.fp 0 m,field a.fp 1 d,field a.fp bs a.b,field a.fp 11 a.p,SlideMemory.basis a.b B]
      [SlideMemory.basis a.p B] F₁)
    (copyChange : Top.PRule w (SlideMatrices.copyMat 1 1 us 42)
      (SlideMemory.copyWrites a.fp (LLL.uBase a.p m d) (2*(d*d)))
      [reg 3 a.fp,field a.fp 1 d,field a.fp 1 d,field a.fp us a.u,field a.fp 42 (LLL.uBase a.p m d),
        SlideMemory.basis a.u (SlideWire.changeGrid U)]
      [SlideMemory.basis (LLL.uBase a.p m d) (SlideWire.changeGrid U)] F₂)
    (copyOut : Top.PRule w (SlideMatrices.copyMat 0 1 43 os) (SlideMemory.copyWrites a.fp a.out (2*(m*d)))
      [reg 3 a.fp,field a.fp 0 m,field a.fp 1 d,field a.fp 43 (SizePass.baseR a.p m d),field a.fp os a.out,
        SlideMemory.basis (SizePass.baseR a.p m d) (applyChange B U)]
      [SlideMemory.basis a.out (applyChange B U)] F₃)
    (hd : 0<d) (wB : ∀ r k, Rational.Width (B r k) W) (wU : ∀ k j, Rational.Width (U k j : ℚ) W)
    (hD : 1+d*(2*W+1) ≤ (w.env 0).width) (wA : ∀ r j, Rational.Width (applyChange B U r j) (w.env 0).width)
    (lim : LLL.limit a.p m d < w.hi) :
    Top.PRule w (SlideMatrices.applyChange 0 1 bs us os) (SlideMemory.applyArea a)
      (SlideMemory.applyInputs a 0 1 bs us os B U) [SlideMemory.basis a.out (applyChange B U)]
      (39+(3+(3+(F₁+(F₂+((39+(applySteps m d W+0))+(F₃+0))))))) := by
  have hf := a.high
  have fpEnd := a.frameEnd
  have bHigh := a.basisFrame.high
  have uHigh := a.changeFrame.high
  have outHigh := a.outFrame.high
  have bFrame := a.basisFrame.separated
  have uFrame := a.changeFrame.separated
  have bEnd := a.basisEnd
  have uEnd := a.changeEnd
  have oEnd := a.outEnd
  obtain ⟨pEnd,rEnd,auxEnd⟩ := SlideMemory.numericalRoom a.p m d
  change a.fp+96 ≤ a.p at fpEnd
  change a.b+2*(m*d) ≤ a.fp ∨ a.fp+96 ≤ a.b at bFrame
  change a.u+2*(d*d) ≤ a.fp ∨ a.fp+96 ≤ a.u at uFrame
  let up := LLL.uBase a.p m d
  let rp := SizePass.baseR a.p m d
  let extent := LLL.limit a.p m d
  change a.p+2*(m*d) ≤ rp at pEnd
  change rp+2*(m*d)=up at rEnd
  change up+2*(d*d) ≤ extent at auxEnd
  have ext : extent<w.hi := lim
  apply Top.beginP
  adv (applyLayoutP w a.fp m d a.p hf (by omega) (by omega) lim.le)
  adv (Top.storeP w a.fp 42 up 194 (by decide) hf (by omega) (by omega))
  adv (Top.storeP w a.fp 43 rp 173 (by decide) hf (by omega) (by omega))
  adv copyIn
  adv copyChange
  apply advanceListP' (applyKernelSeqP w B U a.fp a.p W hf (by omega) hd wB wU hD wA (by omega) lim.le)
  · slide_reads
  · intro i h; slide_intervals
  adv copyOut
  exact Top.finishP (by slide_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern
