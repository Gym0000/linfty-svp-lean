import LinftySVP.Layered.Impl.ReduceBasis.KernDualFrame

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26 Kern

private theorem productB {T X W d p} (U R : Change d) (hp : 257<p) (hd : 0<d) (lim : LLL.limit p d d ≤ T)
    (hX : T.size ≤ X) (uw : ∀ i j, Rational.Width (U i j : ℚ) W) (rw' : ∀ i j, Rational.Width (R i j : ℚ) W)
    (dot : 1+d*(2*W+1) ≤ X) (wr : ∀ i j, Rational.Width (combine U R i j : ℚ) X) :
    let l := LLL.layout p d d hp (fun _ => none)
    let h := LLL.headers p d d
    BRow T X l h LLL.multiply (SlideProduct.inputs U R) (SlideProduct.output U R) (loopSteps d (loopSteps d (dotSteps d W))) := by
  intro l h
  let plane := LLL.vPlane d d
  let f (i j : Fin d) := (combine U R i j : ℚ)
  let st := (LLL.Shape.initial p d d).static
  have E := lllEnv (hp := hp) (bg := fun _ => none) hd lim hX
  have dT : d ≤ T := by
    have h := lim
    unfold LLL.limit LLL.cacheBase at h
    omega
  apply tabulateB plane l h Gram.cols SizePass.rankRows (SlideProduct.inputs U R) f LLL.multiplyEntry
    st.rank ⟨rfl,rfl⟩ (fun _ => ⟨rfl,rfl,rfl⟩) E.hT dT dT hX
  intro j i g
  let sh := (st.counter Gram.cols (by decide) (by decide) (by decide) (by decide) d j.val).counter
    SizePass.rankRows (by decide) (by decide) (by decide) (by decide) d i.val
  let hh := SizePass.rankRows.env (Gram.cols.env h d j.val) d i.val
  have ri : hh 20=some (i.val : ℤ) := rfl
  have cj : hh 16=some (j.val : ℤ) := rfl
  have left (k : Fin d) : g (.inr (.current i k))=some (U i k : ℚ) := by
    rw [show g (.inr (.current i k))=_ from plane.off _ _ _ _ (by intros; simp [plane,LLL.vPlane])]
    rfl
  have right (k : Fin d) : g (.inl (.inr (.change k j)))=some (R k j : ℚ) := by
    rw [show g (.inl (.inr (.change k j)))=_ from plane.off _ _ _ _ (by intros; simp [plane,LLL.vPlane])]
    rfl
  have e : d*(2*d)=2*(d*d) := by ring
  have lim' := lim
  unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR at lim'
  have tu : LLL.uBase p d d+2*i.val+d*(2*d)+2 ≤ T := by unfold LLL.uBase SizePass.limit SizePass.baseR; omega
  have tr : SizePass.baseU p d d+2*j.val+d*(2*d)+2 ≤ T := by omega
  have eq : (fun k => (U i k : ℚ)) ⬝ᵥ (fun k => (R k j : ℚ))=f i j := by
    simp [f,combine,Matrix.mul_apply,dotProduct]
  have run := dotB (a := g) ((E.counter Gram.cols dT j.isLt.le).counter SizePass.rankRows dT i.isLt.le)
    1 sh.rank (sh.uView ri) (sh.rView cj) (sh.vAt ri cj) _ _ left right (uw i) (fun k => rw' k j)
    tu tr dot (eq ▸ wr i j)
  exact eq ▸ run

private theorem squareLayoutP (w : Window) (fp p d : ℕ) (hf : 257<fp) (hp : 257<p)
    (room : fp+11<w.hi) (dh : d<w.hi) (ph : p<w.hi) (lim : LLL.limit p d d ≤ w.hi) :
    Top.PFrag w (SlideWorkspace.layout 1 1 11) SlideDescriptors.bank (SlideMemory.Known (params fp 1 1 11 d d p))
      (SlideDescriptors.Described p d d) 39 := by
  have basic := basicSlotsP w fp 1 1 11 d d p hf (by omega) (by omega) room dh dh ph
  apply Top.PFrag.seq (f := 9) (g := 30) (Q := SlideDescriptors.Basic p d d)
  · apply basic.weaken (fun _ h => h) _ (by decide) le_rfl
    intro u v _ _ out
    simpa only [known_cons,known_nil,and_true,reg,scalar_holds,SlideDescriptors.Basic] using out
  · exact prepareP w p d d hp lim

private theorem productKernelP (w : Window) {d W} (U R : Change d) (fp p : ℕ) (hf : 257<fp) (hp : 257<p)
    (room : fp+11<w.hi) (ph : p<w.hi) (dh : 0<d) (dT : d<w.hi) (lim : LLL.limit p d d ≤ w.hi)
    (uw : ∀ i j, Rational.Width (U i j : ℚ) W) (rw' : ∀ i j, Rational.Width (R i j : ℚ) W)
    (dot : 1+d*(2*W+1) ≤ (w.env 0).width) (wr : ∀ i j, Rational.Width (combine U R i j : ℚ) (w.env 0).width) :
    Top.PRule w (seqs [SlideWorkspace.layout 1 1 11,LLL.multiply]) (LLL.owned p d d)
      (params fp 1 1 11 d d p++[change (LLL.uBase p d d) U,basis (SizePass.baseU p d d) (intMatrixRat R)])
      [change (LLL.vBase p d d) (combine U R)] (38+(SlideProduct.productFee d (width (intMatrixRat U)+width (intMatrixRat R))+0)) := by
  apply Kern2.paidP (paidProductKernel U R fp 1 p hf hp)
  intro u pre
  let l := LLL.layout p d d hp (fun _ => none)
  let xs := [change (LLL.uBase p d d) U,basis (SizePass.baseU p d d) (intMatrixRat R)]
  obtain ⟨paramsIn,arrays⟩ := (known_append _ xs u).mp pre
  obtain ⟨v,k,st,_,fr,desc⟩ := squareLayoutP w fp p d hf hp room dT ph lim u paramsIn
  have lo : p ≤ SizePass.baseU p d d := by
    simp [SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have hi : SizePass.baseU p d d ≤ LLL.uBase p d d := by dsimp [LLL.uBase,SizePass.limit,SizePass.baseR]; omega
  have keep : Safe SlideDescriptors.bank xs := by
    simp only [xs,safe_cons,safe_nil,and_true]
    constructor <;> apply park_plane <;> intro i a b <;> simp [SlideDescriptors.bank] <;> omega
  have data := transport keep fr arrays
  have left := SlideWire.toPairs _ _ _ data.1
  have entry : Represents (l.store (LLL.headers p d d) (SlideProduct.inputs U R)) v := by
    apply SlideArray.entry l _ _ v desc
    rintro ((g|s)|a) q hit
    · contradiction
    · cases s with
      | change i j =>
        obtain rfl : (R i j : ℚ)=q := Option.some.inj hit
        have addr : l.addr (.inl (.inr (.change i j)))=SizePass.baseU p d d+2*(i.val*d+j.val) := by
          simp [l,LLL.layout,SizePass.layout,Layout.banks,SizePass.extra,SizePass.offset,SizePass.baseU]; ring
        rw [addr]; exact (SlideWire.toPairs _ _ _ data.2.1) i j
      | _ => contradiction
    · cases a with
      | current i j => obtain rfl : (U i j : ℚ)=q := Option.some.inj hit; exact left j i
      | _ => contradiction
  have go := Kern2.TPath.ofB (productB U R hp dh lim (window_bits w) uw rw' dot wr)
  obtain ⟨z,n,sz⟩ := go.safe w le_rfl le_rfl v entry
  exact ⟨z,_,st.seq (sz.seq (Steps.skip w z))⟩

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· slide_product_reads); (· intro i hi; slide_product_bounds)))
theorem combineP (w : Window) {d W} (U V : Change d) (fp p up vp dst : ℕ) (hf : 257<fp) (fe : fp+96 ≤ p)
    (u : Buffer fp p up (2*(d*d))) (v : Buffer fp p vp (2*(d*d))) (out : Buffer fp p dst (2*(d*d)))
    (hd : 0<d) (dh : d<w.hi) (lim : LLL.limit p d d < w.hi)
    (uw : ∀ i j, Rational.Width (U i j : ℚ) W) (vw : ∀ i j, Rational.Width (V i j : ℚ) W)
    (wx : W ≤ (w.env 0).width) (dot : 1+d*(2*W+1) ≤ (w.env 0).width)
    (zw : ∀ i j, Rational.Width (combine U V i j : ℚ) (w.env 0).width) :
    Top.PRule w (SlideMatrices.combine 1 20 22 23) (productArea fp p d dst)
      [reg 3 fp,field fp 1 d,field fp 20 up,field fp 22 vp,field fp 23 dst,field fp 11 p,change up U,change vp V]
      [change dst (combine U V)] (combineFee d (width (intMatrixRat U)+width (intMatrixRat V))) := by
  obtain ⟨⟨uh,uf⟩,ue⟩ := u
  obtain ⟨⟨vh,vf⟩,ve⟩ := v
  obtain ⟨⟨oh,_⟩,oe⟩ := out
  change up+2*(d*d) ≤ fp ∨ fp+96 ≤ up at uf
  change vp+2*(d*d) ≤ fp ∨ fp+96 ≤ vp at vf
  let a := LLL.uBase p d d
  let b := SizePass.baseU p d d
  let c := LLL.vBase p d d
  have pb : p ≤ b := by dsimp [b,SizePass.baseU,SizePass.baseC,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  have ba : b+2*(d*d) ≤ a := by dsimp [b,a,LLL.uBase,SizePass.limit,SizePass.baseR]; omega
  have ac : a+2*(d*d)=c := rfl
  have ca : c+2*(d*d) ≤ LLL.limit p d d := by dsimp [c,LLL.limit,LLL.cacheBase]; omega
  have desc : Top.PRule w (SlideWorkspace.layout 1 1 11) SlideDescriptors.bank (params fp 1 1 11 d d p)
      [reg 194 a,reg 172 b,reg 195 c] 38 := by
    apply Kern2.paidP (SlideStraightCost.paid (productLayout fp 1 p d hf) (ok := rfl))
    intro x hx
    obtain ⟨y,k,st,_⟩ := squareLayoutP w fp p d hf (by omega) (by omega) dh (by omega) lim.le x hx
    exact ⟨y,k,st⟩
  apply Top.beginP
  adv desc
  adv (Top.storeP w fp 42 a 194 (by decide) hf (by omega) (by omega))
  adv (Top.storeP w fp 43 b 172 (by decide) hf (by omega) (by omega))
  adv (Top.storeP w fp 44 c 195 (by decide) hf (by omega) (by omega))
  adv (copyP w (SlideWire.changeGrid U) fp 1 1 20 42 up a hf uh (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inr (by omega)) dh dh
    (by omega) (by omega) (by omega) (by omega) (fun i j => width_mono (uw j i) wx))
  have tr := transferSquareP w (SlideWire.changeGrid V) fp vp b 1 22 43 hf vh (by omega) (Or.inl (by omega))
    (by omega) (by omega) (by omega) dh (by omega) (by omega) (by omega) (by omega) (fun i j => width_mono (vw j i) wx)
  change Top.PRule w _ _ _ [basis b (intMatrixRat V)] _ at tr
  adv tr
  apply advanceListP' (productKernelP w U V fp p hf (by omega) (by omega) (by omega) hd dh lim.le uw vw dot zw)
  · slide_product_reads
  · intro i hi; slide_product_bounds
  adv (copyP w (SlideWire.changeGrid (combine U V)) fp 1 1 44 23 c dst hf (by omega) oh (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega)) dh dh
    (by omega) (by omega) (by omega) (by omega) (fun i j => zw j i))
  exact Top.finishP (by slide_read_sources)

end LinftySVP.Layered.Main.Impl.ReduceBasis.KernDual
