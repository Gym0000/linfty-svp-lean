import LinftySVP.Layered.Impl.ReduceBasis.SlideLedgerCaller

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
local notation "Bank" => SlideDescriptors.bank

theorem lllRegs {m d} (B : Mat m d) (p : ℕ) (hp : 257<p) :
    let r := C5.lll B
    Rule LLL.arrayCode (LLL.owned p m d) [reg 160 m,reg 161 d,reg 164 p,basis p B]
      [reg 194 (LLL.uBase p m d),reg 216 r.localOps,reg 217 r.peak,change (LLL.uBase p m d) r.out] := by
  intro r
  apply Fragment.weaken (rawLLL B p hp)
  · simp [Known,reg,SlideDescriptors.Basic]; tauto
  · simp [Known,reg,change,r]

def lllArea (fp p m d dst : ℕ) :=
  Bank ∪ {fp+12,fp+13,fp+42,fp+48} ∪ Finset.Ico p (LLL.limit p m d) ∪ Finset.Ico dst (dst+2*(d*d))

macro "slide_lll_bounds" : tactic => `(tactic|
  (simp only [lllArea,ledgerWrites,copyWrites,fieldWrites,SlideDescriptors.bank,LLL.owned,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,Finset.mem_Icc] at * <;> omega))
macro "slide_lll_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (park_scalar ..).mpr; slide_lll_bounds)
    | (apply park_plane; intro _ _ _; slide_lll_bounds)))
macro "slide_lll_step " t:term : tactic => `(tactic|
  (apply $t; (· slide_lll_reads); (· intro _ _; slide_lll_bounds)))

/-- LLL in the slide caller, from the original operand plane to the copied
change, with the existing local ledger updated by this same LLL execution. -/
theorem lllFrame {m d} (B : Mat m d) (fp p src dst ms ds bs os old pk : ℕ)
    (hf : 257<fp) (frameEnd : fp+96 ≤ p) (fromB : Buffer fp p src (2*(m*d))) (toU : Buffer fp p dst (2*(d*d)))
    (hm : ms<12) (hd : ds<42) (hd₀ : ds≠12) (hd₁ : ds≠13)
    (hb : bs<42) (ho : os<42) (ho₀ : os≠12) (ho₁ : os≠13) :
    let r := C5.lll B
    Rule (SlideMatrices.lll ms ds bs os) (lllArea fp p m d dst)
      [reg 3 fp,field fp ms m,field fp ds d,field fp bs src,field fp os dst,field fp 11 p,
        field fp 12 old,field fp 13 pk,basis src B]
      [change dst r.out,field fp 12 (old+r.localOps),field fp 13 (max pk r.peak)] := by
  intro r
  obtain ⟨⟨sh,sf⟩,se⟩ := fromB
  obtain ⟨⟨dh,df⟩,de⟩ := toU
  change src+2*(m*d) ≤ fp ∨ fp+96 ≤ src at sf
  change dst+2*(d*d) ≤ fp ∨ fp+96 ≤ dst at df
  let up := LLL.uBase p m d
  obtain ⟨bEnd,rEnd,uEnd⟩ := numericalRoom p m d
  change SizePass.baseR p m d+2*(m*d)=up at rEnd
  change up+2*(d*d) ≤ LLL.limit p m d at uEnd
  apply beginRule
  slide_lll_step advance (copyPlane B fp ms ds bs 11 src p hf sh (by omega) (by omega) (by omega) (by decide) (Or.inr se))
  slide_lll_step advance (basicRegs fp ms ds 11 m d p hf)
  slide_lll_step advance (lllRegs B p (by omega))
  slide_lll_step advance (store fp 42 up 194 (by decide))
  slide_lll_step advance (ledgerRule fp old pk r.localOps r.peak hf)
  slide_lll_step advance (copyPlane (SlideWire.changeGrid r.out) fp ds ds 42 os up dst hf (by omega) dh (by omega)
    (by decide) (by omega) (Or.inl (by omega)))
  exact finishRule (by slide_lll_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
