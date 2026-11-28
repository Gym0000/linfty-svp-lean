import LinftySVP.Layered.Impl.ReduceBasis.SlideGramCaller

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open FasterSVP.GDD26 (intMatrixRat)

/-- Retain the physical output pointer as well as both words of every
emitted dual entry. The pointer is what the enclosing wrapper stores. -/
theorem dualRegs {m d} (B : Mat m d) (rev num : Bool) (p : ℕ) (hp : 257<p) :
    Rule (SlideDual.code rev num) (SizePass.owned p m d) [reg 160 m,reg 161 d,reg 164 p,basis p B]
      [reg 173 (SizePass.baseR p m d),basis (SizePass.baseR p m d) (SlideDual.resultMatrix B rev num)] := by
  let l := SizePass.layout p m d hp (fun _ => none)
  let f := SlideDual.arrayPath hp B rev num
  let A := SlideDual.resultMatrix B rev num
  refine ⟨(Classical.choice (f (fun _ => none))).budget,fun w fit u pre => ?_⟩
  obtain ⟨m₀,d₀,p₀,data,_⟩ := pre
  have src := SlideArray.dual hp B u ((scalar_holds ..).mp m₀) ((scalar_holds ..).mp d₀) ((scalar_holds ..).mp p₀)
    (SlideWire.toPairs _ _ _ data)
  obtain ⟨v,j,st,bd,fr,h⟩ := returnFrame l (SizePass.cover hp _) f w u fit src
  have ptr : v 173=(SizePass.baseR p m d : ℤ) := h _ _
    ((l.port (SizePass.headers p m d 0) (SlideDual.outputGrid B A) 13).trans rfl)
  exact ⟨v,j,st,bd,fr,(scalar_holds ..).mpr ptr,SlideWire.fromPairs _ _ _ (SlideDual.pairs hp B _ v h),trivial⟩

theorem transferSquare {d} (A : Mat d d) (fp p dst ds ss os : ℕ) (hf : 257<fp) (hp : 257<p) (hd : 257<dst)
    (sep : p+2*(d*d) ≤ dst ∨ dst+2*(d*d) ≤ p) :
    Rule (SlideMatrices.transfer false ds ds ss os) (SlideFrameCopy.external dst (2*(d*d)))
      [reg 3 fp,field fp ds d,field fp ss p,field fp os dst,basis p A] [basis dst A.transpose] := by
  obtain ⟨b,go⟩ := SlideTransfer.frame A false fp ds ds ss os p dst hf hp hd sep
  refine ⟨{b with steps := SlideTransfer.frameFee false d d},fun w fit u h => ?_⟩
  obtain ⟨ptr,rank,src,dest,data,_⟩ := h
  obtain ⟨v,j,st,bd,fr,out⟩ := go w fit u
    ⟨⟨(scalar_holds ..).mp ptr,(scalar_holds ..).mp rank,(scalar_holds ..).mp rank,(scalar_holds ..).mp src⟩,
      (scalar_holds ..).mp dest,SlideTransfer.pairData _ _ _ (SlideWire.toPairs _ _ _ data)⟩
  exact ⟨v,j,st,bd,fr,SlideWire.fromPairs _ _ _ (fun i j => out j i),trivial⟩

def dualArea (fp p dst m d : ℕ) := SlideDescriptors.bank ∪ {fp+42,fp+48} ∪
  Finset.Ico p (SizePass.limit p m d) ∪ Finset.Ico dst (dst+2*(m*d))

macro "dual_frame_bounds" : tactic => `(tactic|
  (simp only [dualArea,SlideFrameCopy.external,SizePass.owned,copyWrites,fieldWrites,SlideDescriptors.bank,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,Finset.mem_Icc] at * <;> omega))
macro "dual_frame_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; dual_frame_bounds)
    | (apply park_plane; intro _ _ _; dual_frame_bounds)))

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· dual_frame_reads); (· intro j hi; dual_frame_bounds)))
theorem dualFrame {m d} (B : Mat m d) (fp p bp dst ms ds bs os : ℕ) (hf : 257<fp) (fe : fp+96 ≤ p)
    (src : Buffer fp p bp (2*(m*d))) (out : Buffer fp p dst (2*(m*d)))
    (hm : ms<42) (hd : ds<42) (hb : bs<42) (ho : os<42) :
    Rule (SlideMatrices.dual true ms ds bs os) (dualArea fp p dst m d)
      [reg 3 fp,field fp ms m,field fp ds d,field fp bs bp,field fp os dst,field fp 11 p,basis bp B]
      [basis dst (reverseDual B)] := by
  obtain ⟨⟨bh,bf⟩,be⟩ := src
  obtain ⟨⟨dh,df⟩,de⟩ := out
  change bp+2*(m*d) ≤ fp ∨ fp+96 ≤ bp at bf
  have h := numericalRoom p m d
  have bound : SizePass.baseR p m d+2*(m*d)=SizePass.limit p m d := rfl
  apply beginRule
  stp advance (copyPlane B fp ms ds bs 11 bp p hf bh (by omega) (by omega) (by omega) (by decide) (Or.inr be))
  stp advance (basicRegs fp ms ds 11 m d p hf)
  have kernel := dualRegs B true false p (by omega)
  rw [SlideDual.reverse_eq] at kernel
  stp advance kernel
  stp advance (store fp 42 (SizePass.baseR p m d) 173 (by decide))
  stp advance (copyPlane (reverseDual B) fp ms ds 42 os (SizePass.baseR p m d) dst hf (by omega) dh
    (by omega) (by decide) (by omega) (Or.inl (by omega)))
  exact finishRule (by slide_read_sources)

theorem returnDualFrame {d} (U : Change d) (fp p up dst ds us os : ℕ) (hf : 257<fp) (fe : fp+96 ≤ p)
    (src : Buffer fp p up (2*(d*d))) (out : Buffer fp p dst (2*(d*d)))
    (hd : ds<42) (hu : us<42) (ho : os<42) :
    Rule (SlideMatrices.returnDual ds us os) (dualArea fp p dst d d)
      [reg 3 fp,field fp ds d,field fp us up,field fp os dst,field fp 11 p,change up U] [change dst (returnDual U)] := by
  obtain ⟨⟨uh,uf⟩,ue⟩ := src
  obtain ⟨⟨dh,df⟩,de⟩ := out
  have h := numericalRoom p d d
  have bound : SizePass.baseR p d d+2*(d*d)=SizePass.limit p d d := rfl
  have first := transferSquare (SlideWire.changeGrid U) fp up p ds us 11 hf uh (by omega) (Or.inl ue)
  change Rule _ _ _ [basis p (intMatrixRat U)] at first
  apply beginRule
  stp advance first
  stp advance (basicRegs fp ds ds 11 d d p hf)
  have kernel := dualRegs (intMatrixRat U) true true p (by omega)
  rw [SlideDual.return_eq] at kernel
  stp advance kernel
  stp advance (store fp 42 (SizePass.baseR p d d) 173 (by decide))
  stp advance (transferSquare (intMatrixRat (returnDual U)) fp (SizePass.baseR p d d) dst ds 42 os hf (by omega) dh
    (Or.inr (by omega)))
  exact finishRule (by slide_read_sources)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
