import LinftySVP.Layered.Impl.ReduceBasis.SlideTransferFrame
import LinftySVP.Layered.Impl.ReduceBasis.SlideFrameInputs
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallPaid

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open ArrayAudit (facts)
open SlideWire (word changeGrid)
open private evalLocal from LinftySVP.Layered.Impl.ReduceBasis.SlideInstallSeed

def denseTexts := setupTexts ++ [Completion.code,SlideMatrices.transfer true 1 1 19 20]
def denseFee {d} (z : Coeff d) := prefixFee z+SlideTransfer.frameFee true d d
def denseArea (fp cp d : ℕ) := control fp cp d ∪ SlideFrameCopy.external (cp+d*d) (2*(d*d))

/-- Park arbitrary untouched words while accumulating the actual charge. -/
theorem keepPaid {t D P Q c} (f : Paid t D P Q c) {E : Finset ℕ} {P' Q' : Memory → Prop}
    (inc : D⊆E) (input : ∀ u, P' u → P u) (post : ∀ u v, P' u → SameOutside D u v → Q v → Q' v) :
    Paid t E P' Q' c := f.keep inc input post

/-- The completion prefix carries the full incoming frame, the original B, and the old
history cursors. Its charge is identified on the same execution as paidFromSeed. -/
theorem prefixFull {m d} (a : SlidePort.Args m d) (fp : ℕ) (hp : 257<fp) :
    let bp := SlidePort.basisBase fp
    let zp := SlidePort.coeffBase fp m d
    let cp := SlidePort.scratchBase fp a .install
    let h := (SlideFrame.actions allocations).eval (SlidePort.fields fp a .install)
    Paid prefixCode (control fp cp d) (Represents (facts (SlidePort.seed fp a .install)))
      (fun v => SlideFrame.At fp h v ∧ Data (word a.basis) bp v ∧ Data a.coeff zp v ∧
        Columns.Stored v cp (C5.completion a.coeff)) (prefixFee a.coeff) := by
  intro bp zp cp h
  let f := SlidePort.fields fp a .install
  have gap : bp+2*(m*d)  ≤  zp := by dsimp [bp,zp,SlidePort.coeffBase,SlidePort.changeBase]; omega
  have below : fp+SlideCalls.frameWords  ≤  zp := by dsimp [bp,SlidePort.basisBase] at gap; omega
  have after : zp+d  ≤  cp := by
    dsimp [zp,cp,SlidePort.scratchBase,SlidePort.dataBase,SlidePort.descBase,SlidePort.outputBase,SlidePort.Entry.slots]; omega
  have rd := allocationReady (h := f) m d cp rfl rfl rfl
  have cl := evalLocal _ f rd (SlidePort.fields_local fp a .install)
  let family := prefixPath hp f a.coeff cl below after rfl rfl rfl rfl
  have phys := family.weaken (P' := Represents (facts (SlidePort.seed fp a .install)))
    (fun u src => ⟨(SlidePort.readEntry a .install hp src).1,(fromSeed a fp hp u src).2⟩) (fun _ => id)
  obtain ⟨b,go⟩ := phys
  obtain ⟨b',charged⟩ := paidFromSeed a fp hp
  refine ⟨b,fun w fit u src => ?_⟩
  obtain ⟨v,j,st,_,fr,fields,z,U⟩ := go w fit u src
  obtain ⟨_,_,same,le,_,_⟩ := charged b'.window b'.fits_window u src
  refine ⟨v,j,st,(SlideFuel.count_unique st same).le.trans le,fr,fields,?_,z,U⟩
  intro i
  exact (fr _ (by
    dsimp [bp,SlidePort.basisBase,SlideCalls.frameWords] at *
    simp [control,SlideFrame.area,SlideFrame.regs,SlideCalls.frameWords,show ctl=256 from rfl]; omega)).trans
    ((SlidePort.readEntry a .install hp src).2 i)

theorem denseFromSeed {m d} (a : SlidePort.Args m d) (fp : ℕ) (hp : 257<fp) :
    let bp := SlidePort.basisBase fp
    let zp := SlidePort.coeffBase fp m d
    let cp := SlidePort.scratchBase fp a .install
    let h := (SlideFrame.actions allocations).eval (SlidePort.fields fp a .install)
    Paid (seqs denseTexts) (denseArea fp cp d) (Represents (facts (SlidePort.seed fp a .install)))
      (fun v => SlideFrame.At fp h v ∧ Data (word a.basis) bp v ∧ Data a.coeff zp v ∧
        Data (word (changeGrid (C5.completion a.coeff))) (cp+d*d) v) (denseFee a.coeff) := by
  intro bp zp cp h
  let E := denseArea fp cp d
  let U := C5.completion a.coeff
  let P (v : Memory) := SlideFrame.At fp h v ∧ Data (word a.basis) bp v ∧ Data a.coeff zp v ∧ Columns.Stored v cp U
  have gap : bp+2*(m*d) ≤  zp := by dsimp [bp,zp,SlidePort.coeffBase,SlidePort.changeBase]; omega
  have low : fp+SlideCalls.frameWords ≤ bp := le_rfl
  have high : zp+d ≤ cp := by dsimp [zp,cp,SlidePort.scratchBase,SlidePort.dataBase,SlidePort.descBase,SlidePort.outputBase,SlidePort.Entry.slots]; omega
  have rd := allocationReady (h := SlidePort.fields fp a .install) m d cp rfl rfl rfl
  have cl := evalLocal _ _ rd (SlidePort.fields_local fp a .install)
  have addrs := addresses (h := SlidePort.fields fp a .install) m d cp rfl rfl rfl
  let tr := SlideTransfer.frame (FasterSVP.GDD26.intMatrixRat U) true fp 1 1 19 20 cp (cp+d*d) hp
    (by omega) (by omega) (Or.inl (by simp [SlideTransfer.pitch]))
  have ret := keepPaid tr (E := E) Finset.subset_union_right (P' := P) (by
    intro u h₀
    exact ⟨⟨h₀.1.pointer,h₀.1.values _ _ addrs.2.1,h₀.1.values _ _ addrs.2.1,h₀.1.values _ _ addrs.2.2.2.2.1⟩,
      h₀.1.values _ _ addrs.2.2.2.2.2.1,SlideTransfer.compactData _ _ _ h₀.2.2.2⟩)
    (Q' := fun v => SlideFrame.At fp h v ∧ Data (word a.basis) bp v ∧ Data a.coeff zp v ∧ Data (word (changeGrid U)) (cp+d*d) v)
    (by
      intro u v old fr pairs
      have below {p : ℕ} (above : 257<p) (lt : p<cp+d*d) : v p=u p := fr _ (by simp [SlideFrameCopy.external]; omega)
      refine ⟨⟨(fr 3 (by simp [SlideFrameCopy.external]; omega)).trans old.1.pointer,hp,
        fun i z hit => (below (by omega) (by have := cl i z hit; omega)).trans (old.1.values i z hit)⟩,
        fun i => (below (by omega) (by have := i.isLt; omega)).trans (old.2.1 i),
        fun i => (below (by omega) (by have := i.isLt; omega)).trans (old.2.2.1 i),?_⟩
      exact SlideWire.fromPairs _ _ _ (fun i j => pairs j i))
  let xs := setupTexts ++ [Completion.code]
  have firstPart : Paid (seqs xs) E (Represents (facts (SlidePort.seed fp a .install))) P (prefixFee a.coeff) :=
    keepPaid (prefixFull a fp hp) Finset.subset_union_left (fun _ x => x) (fun _ _ _ _ x => x)
  obtain ⟨b,go⟩ := ret
  let t := SlideMatrices.transfer true 1 1 19 20
  have tail : Paid (.seq t .skip) E P (fun v => SlideFrame.At fp h v ∧ Data (word a.basis) bp v ∧ Data a.coeff zp v ∧ Data (word (changeGrid U)) (cp+d*d) v) (SlideTransfer.frameFee true d d) := by
    refine ⟨b,fun w fit u hu => ?_⟩
    obtain ⟨v,j,st,le,fr,out⟩ := go w fit u hu
    exact ⟨v,j+0,st.seq (Steps.skip w v),by omega,fr,out⟩
  exact SlideLink.paid xs (.seq t .skip) firstPart tail

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
