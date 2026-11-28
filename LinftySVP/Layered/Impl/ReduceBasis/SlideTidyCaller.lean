import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLCaller

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

private theorem tidyRegs {m d} (B : Mat m d) (U : Change d) (p : ℕ) (hp : 257<p) :
    let r := C5.tidy B U
    Rule SlideTidy.code (LLL.owned p m d)
      [reg 160 m,reg 161 d,reg 164 p,basis p B,change (LLL.uBase p m d) U]
      [reg 216 r.localOps,reg 217 r.peak,change (LLL.uBase p m d) r.out] := by
  intro r
  apply Fragment.weaken (SlideWire.rawTidy hp B U)
  · intro u h
    simp only [known_cons,known_nil,and_true,reg,scalar_holds,change,basis_holds] at h
    exact h
  · intro v h
    exact ⟨(scalar_holds ..).mpr h.2.1,(scalar_holds ..).mpr h.2.2,h.1,trivial⟩

/-- Tidy in its nested install/move position. All three incoming and
outgoing buffers can independently be on either side of the current frame. -/
theorem tidyFrame {m d} (B : Mat m d) (U : Change d) (fp p bp up dst ms ds bs us os old pk : ℕ)
    (hf : 257<fp) (fe : fp+96 ≤ p)
    (b : Buffer fp p bp (2*(m*d))) (u : Buffer fp p up (2*(d*d))) (out : Buffer fp p dst (2*(d*d)))
    (hm : ms<42) (hd : ds<42) (hd₀ : ds≠12) (hd₁ : ds≠13)
    (hb : bs<42) (hu : us<42) (ho : os<42) (ho₀ : os≠12) (ho₁ : os≠13) :
    let r := C5.tidy B U
    Rule (SlideMatrices.tidy ms ds bs us os) (lllArea fp p m d dst)
      [reg 3 fp,field fp ms m,field fp ds d,field fp bs bp,field fp us up,field fp os dst,field fp 11 p,
        field fp 12 old,field fp 13 pk,basis bp B,change up U]
      [change dst r.out,field fp 12 (old+r.localOps),field fp 13 (max pk r.peak)] := by
  intro r
  obtain ⟨⟨bh,bf⟩,be⟩ := b
  obtain ⟨⟨uh,uf⟩,ue⟩ := u
  obtain ⟨⟨dh,df⟩,de⟩ := out
  change bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp at bf
  change up+2*(d*d) ≤ fp ∨ fp+96 ≤ up at uf
  change dst+2*(d*d) ≤ fp ∨ fp+96 ≤ dst at df
  let c := LLL.uBase p m d
  obtain ⟨bEnd,rEnd,uEnd⟩ := numericalRoom p m d
  change SizePass.baseR p m d+2*(m*d)=c at rEnd
  change c+2*(d*d) ≤ LLL.limit p m d at uEnd
  apply beginRule
  slide_lll_step advance (applyLayout fp ms ds 11 m d p hf)
  slide_lll_step advance (store fp 42 c 194 (by decide))
  slide_lll_step advance (copyPlane B fp ms ds bs 11 bp p hf bh (by omega) (by omega) (by omega) (by decide) (Or.inr be))
  slide_lll_step advance (copyPlane (SlideWire.changeGrid U) fp ds ds us 42 up c hf uh (by omega)
    (by omega) (by omega) (by decide) (Or.inr (by omega)))
  slide_lll_step advance (basicRegs fp ms ds 11 m d p hf)
  slide_lll_step advance (tidyRegs B U p (by omega))
  slide_lll_step advance (ledgerRule fp old pk r.localOps r.peak hf)
  slide_lll_step advance (copyPlane (SlideWire.changeGrid r.out) fp ds ds 42 os c dst hf (by omega) dh
    (by omega) (by decide) (by omega) (Or.inl (by omega)))
  exact finishRule (by slide_lll_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
