import LinftySVP.Layered.Impl.ReduceBasis.KernSize
import LinftySVP.Layered.Impl.ReduceBasis.TopSuffix
import LinftySVP.Layered.Impl.ReduceBasis.TopPublicGlue

/-! The size-reduction core of the suffix pass in the caller's public window,
with explicit step counts. `sizeCodeP` is `SizePass.code` itself: the run
comes from the explicitly bounded path `sizePassB`, the frame from the
existing functional family `SizePass.fullPath` (same memory by
`uniqueMemory`). `suffixCoreP` assembles `Top.SuffixCore`'s exact `PRule`
from the descriptor prefix, the cut load and `sizeCodeP`. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26 MV
open SlideMemory (Slice Known reg field)
open private Top.otherPort from LinftySVP.Layered.Impl.ReduceBasis.TopSuffix

/-- A bounded run with the frame of the functional family. -/
theorem boundedFrame {K : Type} {D : Finset ℕ} {t : Text} {h : Headers} {a b : Grid K} {T X S : ℕ}
    (l : Layout K) (cover : Covers D l) (family : Invocation l t h h a b)
    (bp : BRow T X (l.withBG (fun _ => none)) h t a b S) (w : Window) (hT : T ≤ w.hi)
    (hX : X ≤ (w.env 0).width) (m : Memory) (input : Represents ((l.withBG (fun _ => none)).store h a) m) :
    ∃ v k, Steps w t m v k ∧ k ≤ S ∧ SameOutside D m v ∧ Represents ((l.withBG (fun _ => none)).store h b) v := by
  obtain ⟨v,k,path,fee,rep⟩ := bp.run w hT hX m input
  let f := Classical.choice (family (fun i => some (m i)))
  obtain ⟨v',_,path',_,_,rep'⟩ := f.run f.budget.window m f.budget.fits_window (background_entry l h a m input)
  refine ⟨v,k,path,fee,?_,rep⟩
  intro i hi; rw [uniqueMemory path path']; apply rep'
  let ext := l.withBG (fun i => some (m i))
  have no : ¬ ∃ g, ext.physical g=i := by rintro ⟨g,rfl⟩; exact hi (cover.field g)
  change ext.store h b i=some (m i)
  simp only [Layout.store,dite_eq_right no,finish,if_neg (fun hit => hi (cover.scratch hit))]; rfl

theorem window_bits (w : Window) : w.hi.size ≤ (w.env 0).width := by
  change w.hi.size ≤ w.width+(max w.hi 0).size+2
  rw [Nat.max_zero]; omega

/-- Register form of the size-pass headers. -/
def SizeHeaders (p m d cut : ℕ) (u : Memory) :=
  ∀ i z, SizePass.headers p m d cut i=some z → u i.reg.val=z

/-- `SizePass.code` in the public window `w`: explicit count `sizeSteps m d W`,
every address below `w.hi`, every operand within `(w.env 0).width`. -/
theorem sizeCodeP (w : Window) {m d : ℕ} (B : Mat m d) (p cut W : ℕ) (hp : 257<p)
    (wd : Widths m W (w.env 0).width) (SW : SizeWidth B cut W) (lim : SizePass.limit p m d ≤ w.hi)
    (cT : cut ≤ w.hi) :
    Top.PFrag w SizePass.code (SizePass.owned p m d)
      (fun u => SizeHeaders p m d cut u ∧ SlideArray.Basis u p B)
      (fun v => v 173=(SizePass.baseR p m d : ℤ) ∧ SlideArray.Basis v (SizePass.baseR p m d) (reduceSuffix B cut))
      (sizeSteps m d W) := by
  intro u pre
  let l := SizePass.layout p m d hp (fun _ => none)
  let h := SizePass.headers p m d cut
  let src := SizePass.image (Gram.Data.start B) (SizePass.stage B cut 0)
  let dst := SizePass.image (Gram.stage B d) (SizePass.stage B cut d)
  let family : Invocation l SizePass.code h h src dst := fun bg => SizePass.fullPath hp bg B
  have start : Represents ((l.withBG (fun _ => none)).store h src) u := by
    apply SlideArray.entry l h src u pre.1
    rintro (k|k) q val
    · cases k with
      | basis r c => obtain rfl : B r c=q := Option.some.inj val; exact pre.2 r c
      | _ => contradiction
    · cases k <;> simp [src,SizePass.image,SizePass.stage,SizePass.Tables.grid] at val
  have bp := sizePassB (T := w.hi) (X := (w.env 0).width) hp (fun _ => none) B cut wd SW lim cT (window_bits w)
  obtain ⟨v,k,path,bd,fr,out⟩ := boundedFrame l (SizePass.cover hp _) family bp w le_rfl le_rfl u start
  refine ⟨v,k,path,bd,fr,out _ _ ((l.port h dst 13).trans rfl),?_⟩
  intro i j
  have hit : dst (.inr (.output i j))=some (reduceSuffix B cut i j) := by
    simp [dst,SizePass.image,SizePass.stage,SizePass.Tables.grid]
  have pair := l.known h hit
  have atWord : l.addr (.inr (.output i j))=SizePass.baseR p m d+2*(i.val*d+j.val) := by
    simp [l,SizePass.layout,Layout.banks,SizePass.extra,SizePass.offset,SizePass.baseR,SizePass.baseU]; ring
  rw [←atWord]
  exact ⟨out _ _ pair.1,out _ _ pair.2⟩

/-- The cut load after the descriptor prefix, in the public window (3 steps). -/
theorem cutP (w : Window) {m d : ℕ} (B : Mat m d) (fp p cs cut : ℕ) (hf : 257<fp) (hp : 257<p)
    (slot : fp+cs<w.hi) (cT : cut<w.hi) :
    Top.PFrag w (SlideWorkspace.get cs 174) (SizePass.owned p m d)
      (fun u => SlideDescriptors.Described p m d u ∧ u 3=(fp : ℤ) ∧ u (fp+cs)=(cut : ℤ) ∧ SlideArray.Basis u p B)
      (fun v => SizeHeaders p m d cut v ∧ SlideArray.Basis v p B) 3 := by
  intro u h
  obtain ⟨desc,f3,fc,bas⟩ := h
  have pre : Known [reg 3 fp,field fp cs cut] u := by
    simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds]
    exact ⟨f3,fc⟩
  obtain ⟨v,k,st,bk,fr,out⟩ := Top.loadP w fp cs cut 174 hf slot cT u pre
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at out
  refine ⟨v,k,st,bk,fr.mono (by intro x hx; simp [SizePass.owned] at hx ⊢; omega),?_,?_⟩
  · intro i z hit
    by_cases eq : i=14
    · subst i
      simp [SizePass.headers] at hit
      subst hit; exact out
    · have diff : i.val≠14 := fun e => eq (Fin.ext e)
      exact (fr _ (by simp [Port.reg]; omega)).trans (desc _ _ (Top.otherPort eq hit))
  · intro i j; have old := bas i j
    exact ⟨(fr _ (by simp; omega)).trans old.num,(fr _ (by simp; omega)).trans old.den⟩

/-- `Top.SuffixCore w B fp p cs cut (F₀+(3+(sizeSteps n n W+0)))`, i.e. exactly
the `PRule` consumed by `suffixFrameP`, from the descriptor prefix
`SlideWorkspace.layout 0 1 11` in the same window with count `F₀`. -/
theorem suffixCoreP (w : Window) {n : ℕ} (B : RationalBasis n) (fp p cs cut W F₀ : ℕ) (hf : 257<fp) (hp : 257<p)
    (prefixP : Top.PFrag w (SlideWorkspace.layout 0 1 11) (SizePass.owned p n n)
      (Known [reg 3 fp,field fp 0 n,field fp 1 n,field fp 11 p,field fp cs cut,SlideMemory.basis p B])
      (fun u => SlideDescriptors.Described p n n u ∧ u 3=(fp : ℤ) ∧ u (fp+cs)=(cut : ℤ) ∧ SlideArray.Basis u p B) F₀)
    (slot : fp+cs<w.hi) (wd : Widths n W (w.env 0).width) (SW : SizeWidth B cut W)
    (lim : SizePass.limit p n n ≤ w.hi) (cT : cut<w.hi) :
    Top.PRule w (seqs [SlideWorkspace.layout 0 1 11,SlideWorkspace.get cs 174,SizePass.code]) (SizePass.owned p n n)
      [reg 3 fp,field fp 0 n,field fp 1 n,field fp 11 p,field fp cs cut,SlideMemory.basis p B]
      [reg 173 (SizePass.baseR p n n),SlideMemory.basis (SizePass.baseR p n n) (reduceSuffix B cut)]
      (F₀+(3+(sizeSteps n n W+0))) := by
  have last : Top.PFrag w .skip (SizePass.owned p n n)
      (fun v => v 173=(SizePass.baseR p n n : ℤ) ∧ SlideArray.Basis v (SizePass.baseR p n n) (reduceSuffix B cut))
      (Known [reg 173 (SizePass.baseR p n n),SlideMemory.basis (SizePass.baseR p n n) (reduceSuffix B cut)]) 0 :=
    fun u h => ⟨u,0,Steps.skip w u,le_rfl,SameOutside.refl _ _,by
      simp [SlideMemory.Known,reg]; exact ⟨h.1,SlideWire.fromPairs _ _ _ h.2⟩⟩
  exact prefixP.seq ((cutP w B fp p cs cut hf hp slot cT).seq
    ((sizeCodeP w B p cut W hp wd SW lim cT.le).seq last))

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern
