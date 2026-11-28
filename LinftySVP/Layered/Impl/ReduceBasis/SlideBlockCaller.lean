import LinftySVP.Layered.Impl.ReduceBasis.SlideMatrixApply
import LinftySVP.Layered.Impl.ReduceBasis.SlideTailRead

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
local notation "Bank" => SlideDescriptors.bank

theorem basicRegs (fp ms ds ps m d p : ℕ) (hf : 257<fp) :
    Rule (SlideWorkspace.basic ms ds ps) Bank (params fp ms ds ps m d p) [reg 160 m,reg 161 d,reg 164 p] := by
  apply Fragment.weaken (SlideDescriptors.basic fp ms ds ps m d p hf) (fun _ h => params_ok.mp h)
  intro u h
  simpa [Known,reg,SlideDescriptors.Basic] using h

@[simp] theorem basis_holds {m d} (p : ℕ) (B : Mat m d) (u : Memory) :
    (basis p B).Holds u ↔ SlideInstall.Data (SlideWire.word B) p u := Iff.rfl

theorem blockRegs {m d} (B : Mat m d) (start len p : ℕ) (hp : 257<p) :
    Rule SlideBlock.arrayCode (SlideBlock.owned p m d len)
      [reg 160 m,reg 161 d,reg 164 p,reg 182 start,reg 183 len,basis p B]
      [reg 184 (SlideBlock.target p m d),basis (SlideBlock.target p m d) (C5.block B start len)] := by
  apply Fragment.weaken (rawBlock B start len p hp)
  · simp [Known,reg,SlideDescriptors.Basic]
    tauto
  · simp [Known,reg]

structure Buffer (fp p addr n : ℕ) : Prop extends Apart fp addr n where
  ending : addr+n ≤ p

def blockArea (fp p m d len dst : ℕ) :=
  Bank ∪ {fp+42,fp+48} ∪ Finset.Ico p (SlideBlock.limit p m d len) ∪ Finset.Ico dst (dst+2*(m*len))

macro "slide_block_bounds" : tactic => `(tactic|
  (simp only [blockArea,SlideBlock.owned,SlideBlock.limit,copyWrites,fieldWrites,SlideDescriptors.bank,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,Finset.mem_Icc] at * <;> omega))
macro "slide_block_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; slide_block_bounds)
    | (apply park_plane; intro _ _ _; slide_block_bounds)))
macro "slide_block_step " t:term : tactic => `(tactic|
  (apply $t; (· slide_block_reads); (· intro _ _; slide_block_bounds)))

/-- Block extraction from an enclosing slide frame. The output and input may reside
on either side of the frame. The target address comes from the numerical return. -/
theorem blockFrame {m d} (B : Mat m d) (fp p src dst ms ds bs ss ls os start len : ℕ)
    (hf : 257<fp) (frameEnd : fp+96 ≤ p) (fromB : Buffer fp p src (2*(m*d))) (toB : Buffer fp p dst (2*(m*len)))
    (hm : ms<42) (hd : ds<42) (hb : bs<42) (hs : ss<42) (hl : ls<42) (ho : os<42) :
    Rule (SlideMatrices.blockMatrix ms ds bs ss ls os) (blockArea fp p m d len dst)
      [reg 3 fp,field fp ms m,field fp ds d,field fp bs src,field fp ss start,field fp ls len,
        field fp os dst,field fp 11 p,basis src B]
      [basis dst (C5.block B start len)] := by
  obtain ⟨⟨srcHi,srcFrame⟩,srcEnd⟩ := fromB
  obtain ⟨⟨dstHi,-⟩,dstEnd⟩ := toB
  change src+2*(m*d) ≤ fp ∨ fp+96 ≤ src at srcFrame
  let target := SlideBlock.target p m d
  have room : p+2*(m*d) ≤ target := by
    dsimp [target,SlideBlock.target,Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega
  apply beginRule
  slide_block_step advance (copyPlane B fp ms ds bs 11 src p hf srcHi (by omega) (by omega) (by omega) (by decide) (Or.inr srcEnd))
  slide_block_step advance (basicRegs fp ms ds 11 m d p hf)
  slide_block_step advance (loadField fp ss start 182 hf)
  slide_block_step advance (loadField fp ls len 183 hf)
  slide_block_step advance (blockRegs B start len p (by omega))
  slide_block_step advance (store fp 42 target 184 (by decide))
  slide_block_step advance (copyPlane (C5.block B start len) fp ms ls 42 os target dst hf (by omega) dstHi
    (by omega) (by decide) (by omega) (Or.inl (by omega)))
  exact finishRule (by slide_block_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
