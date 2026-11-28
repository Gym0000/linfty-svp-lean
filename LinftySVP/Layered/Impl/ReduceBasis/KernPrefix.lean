import LinftySVP.Layered.Impl.ReduceBasis.KernSuffix

/-! The descriptor prefix `SlideWorkspace.layout 0 1 11` of the suffix core in
the public window: three frame loads and the fixed LLL descriptor arithmetic,
with explicit count. With it, `suffixCorePublic` is `Top.SuffixCore` without
any hypothesis about the prefix. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 MV
open SlideMemory (Slice Known reg field)
open private LLL.complete LLL.built LLL.completed from LinftySVP.Layered.Impl.ReduceBasis.LLLEntry
open private SlideDescriptors.cover from LinftySVP.Layered.Impl.ReduceBasis.SlideDescriptors

/-- Operand widths of a straight header computation. -/
def ArithBd (X : ℕ) : List Arith → Headers → Prop
  | [], _ => True
  | o::os, h => (match o with
      | .lit _ z => bits z ≤ X
      | .add _ x y | .sub _ x y | .mul _ x y | .div _ x y => bits ((h x).getD 0) ≤ X ∧ bits ((h y).getD 0) ≤ X) ∧
      ArithBd X os (o.update h)

theorem arithB {T X : ℕ} {K} (l : Layout K) (a : Grid K) (hT : 257 ≤ T) :
    ∀ (ops : List Arith) (h : Headers), defined ops h → ArithBd X ops h →
      BPath T X (arithmetic ops) (l.store h a) (l.store (result ops h) a) ops.length
  | [], h, _, _ => BPath.skip _
  | o::os, h, ok, bd => by
    have read : (access (l.store h a) o.op).ready (l.store h a) := by
      have ready := ok.1
      cases o <;> simp_all [Arith.ready,Arith.op,Access.ready,access,access.bin,word,Option.isSome_iff_exists]
      all_goals obtain ⟨⟨v,hv⟩,⟨z,hz⟩⟩ := ready; simp [hv,hz]
    have det : ∀ d, o.op.lower bank 0≠.fairBit d := by cases o <;> simp [Arith.op,Named.Op.lower]
    have fst : BPath T X (.atom o.op) (l.store h a) (after (l.store h a) o.op) 1 := by
      refine ⟨atom (l.store h a) o.op det read,atom_bd det read ?_ ?_ (by omega)⟩
      · intro x hx
        cases o <;> simp [Arith.op,access,access.bin] at hx <;> (try rcases hx with rfl|rfl|rfl) <;>
          (try subst hx) <;> simp only [Port.reg] <;> omega
      · have b1 := bd.1
        intro z hz
        cases o <;> simp [Arith.op,access,access.bin,word] at hz b1 ⊢ <;> (try rcases hz with rfl|rfl) <;>
          (try subst hz) <;> simp_all
    have transfer : after (l.store h a) o.op=l.store (o.update h) a := by
      rw [Arith.update,l.setPort]; cases o <;> simp [Arith.op,Arith.dst,Arith.val,after,access,access.bin,word]
    rw [transfer] at fst
    have rest := arithB l a hT os _ ok.2 bd.2
    exact (fst.seq rest).mono (by simp [Nat.add_comm])

theorem conditionalB {T X : ℕ} {s u : Store} (r : Reg) (x : ℤ) (v : s r.val=some x) (hole : u ctl=none)
    {yes no : Text} {S : ℕ} (hT : 257 ≤ T) (wx : bits x ≤ X)
    (on : 0<x → BPath T X yes s u S) (off : ¬0<x → BPath T X no s u S) :
    BPath T X (.ifPos r yes no) s u (3+S) := by
  by_cases h : 0<x
  · obtain ⟨f,hf⟩ := on h
    refine ⟨⟨(⟨1,257,bits x⟩ : Budget).join f.budget,f.changes,?_⟩,
      ((⟨le_rfl,hT,wx⟩ : Bd ⟨1,257,bits x⟩ 1 T X).join hf).mono (by omega)⟩
    intro w m fit rep
    obtain ⟨⟨cap,width⟩,rest⟩ := Budget.fits_join.mp fit
    have g := rep r.val x v
    obtain ⟨z,k,st,bd,fr,out⟩ := f.run w m rest rep
    exact ⟨z,_,Steps.ifTrue (g ▸ h) (by change 256 < w.hi; change 257 ≤ w.hi at cap; omega) (g ▸ width) st,
      Nat.add_le_add_left bd 1,fr,out⟩
  · obtain ⟨f,hf⟩ := off h
    refine ⟨⟨(⟨3,257,bits x⟩ : Budget).join f.budget,f.changes,?_⟩,(⟨le_rfl,hT,wx⟩ : Bd ⟨3,257,bits x⟩ 3 T X).join hf⟩
    intro w m fit rep
    obtain ⟨⟨cap,width⟩,rest⟩ := Budget.fits_join.mp fit
    have g := rep r.val x v
    obtain ⟨z,k,st,bd,fr,out⟩ := f.run w m rest rep
    refine ⟨_,_,Steps.ifFalse (g ▸ h) (by change 256 < w.hi; change 257 ≤ w.hi at cap; omega) (g ▸ width) st,?_,
      fr.update (Finset.mem_union_left _ (by simp [temps])) 1,?_⟩
    · change k ≤ f.budget.steps at bd
      change _ ≤ 3+f.budget.steps; omega
    · intro i y hy
      by_cases e : i=ctl
      · subst e; rw [hole] at hy; contradiction
      · rw [Finsupp.update_apply,if_neg e]; exact out i y hy

theorem descriptorBd {T X : ℕ} (p m d : ℕ) (hp : 257<p) (lim : LLL.limit p m d ≤ T) (hX : T.size ≤ X) :
    ArithBd X LLL.descriptorOps (LLL.basicHeaders p m d) := by
  have e1 : m*(2*d)=2*(m*d) := by ring
  have e2 : d*(2*d)=2*(d*d) := by ring
  unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC
    Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at lim
  have l1 : ((m : ℤ)*(2*(d : ℤ)))=2*((m*d : ℕ) : ℤ) := by push_cast; ring
  have l2 : ((d : ℤ)*(2*(d : ℤ)))=2*((d*d : ℕ) : ℤ) := by push_cast; ring
  have l3 : ((m : ℤ)*2)=2*(m : ℤ) := by ring
  simp [LLL.descriptorOps,ArithBd,Arith.update,Arith.dst,Arith.val,LLL.basicHeaders,Function.update_apply]
  bd_close

theorem prepareB {T X : ℕ} {K} (l : Layout K) (a : Grid K) (p m d : ℕ) (hp : 257<p)
    (lim : LLL.limit p m d ≤ T) (hX : T.size ≤ X) :
    BPath T X LLL.prepare (l.store (LLL.basicHeaders p m d) a) (l.store (LLL.headers p m d) a) 30 := by
  have hT : 257 ≤ T := by
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC
      Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at lim
    omega
  have dT : d+1 ≤ T := by
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC
      Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG at lim
    omega
  let h := result LLL.descriptorOps (LLL.basicHeaders p m d)
  let out := Function.update h (28 : Port) (some ((d-1 : ℕ) : ℤ))
  have ok : defined LLL.descriptorOps (LLL.basicHeaders p m d) := by
    simp [LLL.descriptorOps,defined,Arith.ready,Arith.update,Arith.dst,Arith.val,LLL.basicHeaders,Function.update_apply]
  have build := arithB l a hT LLL.descriptorOps _ ok (descriptorBd p m d hp lim hX)
  have rank : h 1=some (d : ℤ) := by rfl
  have one : h 67=some 1 := by rfl
  have branches : BPath T X (.ifPos (Port.reg 1) (ArrayKernel.arithmetic [.sub 28 1 67]) .skip)
      (l.store h a) (l.store out a) (3+1) := by
    apply conditionalB (Port.reg 1) (d : ℤ) ((l.port h a 1).trans rank) (l.publicStore out a ctl (by simp [temps])) hT
      (bits_le (by omega) (by omega) hX)
    · intro pos
      have decr := arithB (T := T) (X := X) l a hT [.sub 28 1 67] h (by simp [defined,Arith.ready,rank,one])
        (by simp [ArithBd,rank,one]; bd_close)
      have e : ((d : ℤ)-1)=((d-1 : ℕ) : ℤ) := by omega
      change BPath T X _ (l.store h a) (l.store (Function.update h 28 (some ((d-1 : ℕ) : ℤ))) a) _
      simpa only [result,Arith.update,Arith.dst,Arith.val,rank,one,Option.getD_some,e] using
        decr.mono (by simp : [Arith.sub 28 1 67].length ≤ 1)
    · intro neg
      have hd : d=0 := by omega
      have eo : out=h := by
        funext i; by_cases eq : i=28 <;>
          simp [out,eq,hd,h,LLL.descriptorOps,result,Arith.update,Arith.dst,Arith.val]
      rw [eo]; exact (BPath.skip _).mono (by norm_num)
  exact ((build.seq branches).weaken (headers_inc l a (LLL.complete p m d))).mono (by simp [LLL.descriptorOps])

theorem boundedFrame2 {K : Type} {D : Finset ℕ} {t : Text} {h h' : Headers} {a b : Grid K} {T X S : ℕ}
    (l : Layout K) (cover : Covers D l) (family : Invocation l t h h' a b)
    (bp : BPath T X t ((l.withBG (fun _ => none)).store h a) ((l.withBG (fun _ => none)).store h' b) S)
    (w : Window) (hT : T ≤ w.hi) (hX : X ≤ (w.env 0).width) (m : Memory)
    (input : Represents ((l.withBG (fun _ => none)).store h a) m) :
    ∃ v k, Steps w t m v k ∧ k ≤ S ∧ SameOutside D m v ∧ Represents ((l.withBG (fun _ => none)).store h' b) v := by
  obtain ⟨v,k,path,fee,rep⟩ := bp.run w hT hX m input
  let f := Classical.choice (family (fun i => some (m i)))
  obtain ⟨v',_,path',_,_,rep'⟩ := f.run f.budget.window m f.budget.fits_window (background_entry l h a m input)
  refine ⟨v,k,path,fee,?_,rep⟩
  intro i hi; rw [uniqueMemory path path']; apply rep'
  let ext := l.withBG (fun i => some (m i))
  have no : ¬ ∃ g, ext.physical g=i := by rintro ⟨g,rfl⟩; exact hi (cover.field g)
  change ext.store h' b i=some (m i)
  simp only [Layout.store,dite_eq_right no,finish,if_neg (fun hit => hi (cover.scratch hit))]; rfl

/-- The descriptor arithmetic in the public window: 30 instructions at most. -/
theorem prepareP (w : Window) (p m d : ℕ) (hp : 257<p) (lim : LLL.limit p m d ≤ w.hi) :
    Top.PFrag w LLL.prepare SlideDescriptors.bank (SlideDescriptors.Basic p m d)
      (SlideDescriptors.Described p m d) 30 := by
  intro u h
  let a : Grid Empty := Empty.elim
  let f : Invocation SlideDescriptors.emptyLayout LLL.prepare (LLL.basicHeaders p m d) (LLL.headers p m d) a a :=
    fun bg => LLL.preparePath (SlideDescriptors.emptyLayout.withBG bg) a p m d
  have bp := prepareB (T := w.hi) (X := (w.env 0).width) (SlideDescriptors.emptyLayout.withBG (fun _ => none)) a
    p m d hp lim (window_bits w)
  obtain ⟨v,k,path,bd,fr,out⟩ := boundedFrame2 SlideDescriptors.emptyLayout SlideDescriptors.cover f bp w le_rfl le_rfl u
    (SlideArray.entry SlideDescriptors.emptyLayout _ _ _ (SlideArray.heads _ h.1 h.2.1 h.2.2) (fun i => i.elim))
  exact ⟨v,k,path,bd,fr,fun i z hi => out _ _ (((SlideDescriptors.emptyLayout.withBG (fun _ => none)).port _ a i).trans hi)⟩

/-- The three frame loads of the descriptor prefix (9 instructions). -/
theorem basicP (w : Window) (fp m d p : ℕ) (hf : 257<fp) (room : fp+11<w.hi) (vm : m<w.hi) (vd : d<w.hi)
    (vp : p<w.hi) :
    Top.PFrag w (SlideWorkspace.basic 0 1 11) SlideDescriptors.bank
      (fun u => u 3=(fp : ℤ) ∧ u (fp+0)=(m : ℤ) ∧ u (fp+1)=(d : ℤ) ∧ u (fp+11)=(p : ℤ))
      (SlideDescriptors.Basic p m d) 9 := by
  intro u h
  obtain ⟨h3,h0,h1,h11⟩ := h
  obtain ⟨v1,k1,s1,b1,f1,o1⟩ := Top.loadP w fp 0 m 160 hf (by omega) vm u
    (by simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds]
        exact ⟨h3,h0⟩)
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at o1
  have g3 : v1 3=(fp : ℤ) := (f1 3 (by simp)).trans h3
  have g11 : v1 (fp+11)=(p : ℤ) := (f1 (fp+11) (by simp; omega)).trans h11
  obtain ⟨v2,k2,s2,b2,f2,o2⟩ := Top.loadP w fp 1 d 161 hf (by omega) vd v1
    (by simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds]
        exact ⟨g3,(f1 (fp+1) (by simp; omega)).trans h1⟩)
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at o2
  obtain ⟨v3,k3,s3,b3,f3,o3⟩ := Top.loadP w fp 11 p 164 hf (by omega) vp v2
    (by simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds]
        exact ⟨(f2 3 (by simp)).trans g3,(f2 (fp+11) (by simp; omega)).trans g11⟩)
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at o3
  have sub (r : ℕ) (hr : 10 ≤ r ∧ r < 257) : ({155,r} : Finset ℕ) ⊆ SlideDescriptors.bank := by
    intro x hx; simp [SlideDescriptors.bank] at hx ⊢; omega
  refine ⟨v3,k1+(k2+(k3+0)),s1.seq (s2.seq (s3.seq (Steps.skip w v3))),by omega,
    (f1.mono (sub 160 (by omega))).trans ((f2.mono (sub 161 (by omega))).trans (f3.mono (sub 164 (by omega)))),?_⟩
  exact ⟨(f3 160 (by simp)).trans ((f2 160 (by simp)).trans o1),(f3 161 (by simp)).trans o2,o3⟩

/-- The descriptor prefix `SlideWorkspace.layout 0 1 11` in the public window (39 instructions). -/
theorem layoutP (w : Window) {n : ℕ} (B : RationalBasis n) (fp p cs cut : ℕ) (hf : 257<fp) (hp : 257<p)
    (room : fp+11<w.hi) (slot : fp+cs<w.hi) (lim : LLL.limit p n n ≤ w.hi) :
    Top.PFrag w (SlideWorkspace.layout 0 1 11) (SizePass.owned p n n)
      (Known [reg 3 fp,field fp 0 n,field fp 1 n,field fp 11 p,field fp cs cut,SlideMemory.basis p B])
      (fun u => SlideDescriptors.Described p n n u ∧ u 3=(fp : ℤ) ∧ u (fp+cs)=(cut : ℤ) ∧ SlideArray.Basis u p B)
      39 := by
  have big : p+2*(n*n)+4 ≤ LLL.limit p n n := by
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU SizePass.baseC
      Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG; omega
  have nn : n ≤ n*n ∨ n=0 := by rcases n with _|n <;> simp [Nat.le_mul_self]
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds] at h
  obtain ⟨h3,h0,h1,h11,hc,hb⟩ := h
  obtain ⟨v1,k1,s1,b1,f1,o1⟩ := basicP w fp n n p hf room (by omega) (by omega) (by omega) u ⟨h3,h0,h1,h11⟩
  obtain ⟨v2,k2,s2,b2,f2,o2⟩ := prepareP w p n n hp lim v1 o1
  have fr := f1.trans f2
  have own : SlideDescriptors.bank ⊆ SizePass.owned p n n := by
    intro x hx; simp [SlideDescriptors.bank,SizePass.owned] at hx ⊢; omega
  refine ⟨v2,k1+k2,s1.seq s2,by omega,fr.mono own,o2,(fr 3 (by simp [SlideDescriptors.bank])).trans h3,
    (fr (fp+cs) (by simp [SlideDescriptors.bank]; omega)).trans hc,?_⟩
  intro i j; have old := (SlideWire.toPairs B p u hb) i j
  exact ⟨(fr _ (by simp [SlideDescriptors.bank]; omega)).trans old.num,
    (fr _ (by simp [SlideDescriptors.bank]; omega)).trans old.den⟩

/-- The suffix core count: 39 prefix instructions, the 3-instruction cut load
and `SizePass.code`. -/
def coreSteps (n W : ℕ) := 39+(3+(sizeSteps n n W+0))

/-- **`Top.SuffixCore w B fp p cs cut (coreSteps n W)`** with no hypothesis on
any sub-budget: the explicit premises are the window room, the global widths
`Widths n W (w.env 0).width` and the entry widths `SizeWidth B cut W`. -/
theorem suffixCorePublic (w : Window) {n : ℕ} (B : RationalBasis n) (fp p cs cut W : ℕ) (hf : 257<fp)
    (hp : 257<p) (room : fp+11<w.hi) (slot : fp+cs<w.hi) (lim : LLL.limit p n n ≤ w.hi) (cT : cut<w.hi)
    (wd : Widths n W (w.env 0).width) (SW : SizeWidth B cut W) :
    Top.PRule w (seqs [SlideWorkspace.layout 0 1 11,SlideWorkspace.get cs 174,SizePass.code]) (SizePass.owned p n n)
      [reg 3 fp,field fp 0 n,field fp 1 n,field fp 11 p,field fp cs cut,SlideMemory.basis p B]
      [reg 173 (SizePass.baseR p n n),SlideMemory.basis (SizePass.baseR p n n) (reduceSuffix B cut)]
      (coreSteps n W) := by
  have sl : SizePass.limit p n n ≤ w.hi := by
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase at lim; omega
  exact suffixCoreP w B fp p cs cut W 39 hf hp (layoutP w B fp p cs cut hf hp room slot lim) slot wd SW sl cT

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern
