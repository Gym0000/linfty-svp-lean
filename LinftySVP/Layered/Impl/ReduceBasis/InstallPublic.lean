import LinftySVP.Layered.Impl.ReduceBasis.TopPublicSuffix
import LinftySVP.Layered.Impl.ReduceBasis.TopCallees
import LinftySVP.Layered.Proofs.C5.WidthsExplicitWords
import LinftySVP.Layered.Proofs.C5.WidthsExplicitInstall

/-! **The install transaction of the public window.**

The install of round `j` runs in the caller's own window: the frame that
lays out the child, the transfer of the selected coefficient vector and
the child call frame are ordinary instructions of the round. This file
checks them against the window itself: every address of every instruction
is below `w.hi` and every operand has at most the window's width in bits.
The widths of the transferred data are the explicit widths of lane cwork
(`WidthsExplicitWords`, `WidthsExplicitInstall`). -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (Slice Known Journal reg field scalar change basis coeff)

/-! ### The area and the reads of the install -/


/-! The reads and the writes of one frame macro, against its own area. -/
macro "own_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (SlideMemory.park_scalar ..).mpr; try simp <;> omega)
    | (apply SlideMemory.park_plane; intro _ _ _; try simp <;> omega)
    | (apply SlideMemory.parkCoeff; intro _ _ _; try simp <;> omega)))
macro "own_writes" : tactic => `(tactic|
  (intro i h; first | exact h | exact Finset.mem_union_left _ h | (try simp at h ⊢ <;> omega)))

/-! ### Frame macros the install needs -/

/-- The product of two window-resident words, in the public window. -/
theorem mulP (w : Window) (x y : ℕ) (high : 256<w.hi) (hx : x<w.hi) (hy : y<w.hi) (val : x*y<w.hi) :
    PRule w (MV.op (.mul 152 152 153)) {152} [reg 152 x,reg 153 y] [reg 152 (x*y)] 1 := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
  obtain ⟨hx,hy⟩ := h
  refine ⟨evalBlock [.mul 152 152 153] u,1,Steps.atom (.mul 152 152 153) (by simp [Named.Op.lower]) (by
      simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,hx,hy]
      window_close),le_rfl,?_,?_⟩
  · exact evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress])
  · simp [SlideMemory.known_cons,reg,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,hx,hy]

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply advanceP $t; (· own_reads); (· own_writes)))
/-- `SlideWorkspace.mulSlot` in the public window. -/
theorem mulSlotP (w : Window) (fp dst a b x y : ℕ) (hp : 257<fp) (high : 256<w.hi) (hx : x<w.hi)
    (hy : y<w.hi) (s1 : fp+a<w.hi) (s2 : fp+b<w.hi) (s3 : fp+dst<w.hi) (val : x*y<w.hi) :
    PRule w (SlideWorkspace.mulSlot dst a b) {152,153,155,fp+dst} [reg 3 fp,field fp a x,field fp b y]
      [field fp dst (x*y)] 10 := by
  apply beginP
  refine PFrag.fee (f := 3+(3+(1+(3+0)))) ?_ (by norm_num)
  adv (loadP w fp a x 152 hp s1 hx)
  adv (loadP w fp b y 153 hp s2 hy)
  adv (mulP w x y high hx hy val)
  adv (storeP w fp dst (x*y) 152 (by decide) hp s3 (by omega))
  exact finishP (by own_reads)

/-- `SlideWorkspace.addSlot` with a zero addend, in the public window. -/
theorem addSlotZeroP (w : Window) (fp dst a b x : ℕ) (hp : 257<fp) (s1 : fp+a<w.hi) (s2 : fp+b<w.hi)
    (s3 : fp+dst<w.hi) (hx : x<w.hi) :
    PRule w (SlideWorkspace.addSlot dst a b) {152,153,155,fp+dst} [reg 3 fp,field fp a x,field fp b 0]
      [field fp dst x] 10 := by
  simpa only [Nat.add_zero] using addSlotP w fp dst a b x 0 hp s1 s2 s3 (by omega)

/-- `SlideWorkspace.mulSlot` with a zero factor, in the public window. -/
theorem mulSlotZeroP (w : Window) (fp dst a b y : ℕ) (hp : 257<fp) (high : 256<w.hi) (hy : y<w.hi)
    (s1 : fp+a<w.hi) (s2 : fp+b<w.hi) (s3 : fp+dst<w.hi) :
    PRule w (SlideWorkspace.mulSlot dst a b) {152,153,155,fp+dst} [reg 3 fp,field fp a 0,field fp b y]
      [field fp dst 0] 10 := by
  simpa only [Nat.zero_mul] using mulSlotP w fp dst a b 0 y hp high (by omega) hy s1 s2 s3 (by omega)

/-- `SlideCalls.toChild` in the public window: the word in register `r` is
stored in the child slot `slot` of the frame whose base is in register 151. -/
theorem toChildP (w : Window) (base slot : ℕ) (r : MV.R) (nr : r.val≠155) (val : ℕ)
    (high : 256<w.hi) (hb : base<w.hi) (sum : base+slot<w.hi) (hv : val<w.hi) :
    PRule w (SlideCalls.toChild slot r) {155,base+slot} [reg 151 base,reg r.val val]
      [field base slot val] 3 := by
  intro u h
  simp only [SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,SlideMemory.scalar_holds] at h
  obtain ⟨h151,hr⟩ := h
  have loc : ((base : ℤ)+slot).toNat=base+slot := by omega
  refine ⟨evalBlock [.const 155 (slot : ℤ),.add 155 151 155,.store 155 r] u,3,Steps.block _ ?_,le_rfl,?_,?_⟩
  · simp [safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
      Op.eval,Finsupp.update_apply,h151,hr,loc,nr]
    window_close
  · exact evalBlock_frame (by simp [writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,
      Finsupp.update_apply,h151,loc])
  · simp [SlideMemory.known_cons,field,SlideMemory.scalar_holds,evalBlock,Named.Op.lower,
      bank,Op.eval,Finsupp.update_apply,h151,hr,nr,loc]

set_option hygiene false in local macro "stp " t:term : tactic =>
  `(tactic| (apply $t; (· own_reads); (· own_writes)))
/-- `SlideCalls.passField` in the public window: one parent frame word is
moved into a child frame slot. -/
theorem passFieldP (w : Window) (fp base src dst : ℕ) (x : ℕ) (hp : 257<fp) (hf : fp+src<w.hi)
    (high : 256<w.hi) (hb : base<w.hi) (sum : base+dst<w.hi) (val : x<w.hi) :
    PRule w (SlideCalls.passField dst src) {155,152,base+dst}
      [reg 3 fp,reg 151 base,field fp src x] [field base dst x] 6 := by
  apply beginP
  refine PFrag.fee (f := 3+3) ?_ (by norm_num)
  adv (loadP w fp src x 152 hp hf val)
  stp lastP (toChildP w base dst 152 (by decide) x high (by omega) (by omega) val)
  · own_reads

/-- `SlideCopy.fromSlots` in the public window: the count and the two ends
are read from the frame, the words are copied inside the window. -/
theorem fromSlotsP (w : Window) {n} (x : Fin n → ℤ) (fp slot srcSlot dstSlot src dst : ℕ)
    (high : 256<w.hi) (hf : 257<fp) (hslot : fp+slot<w.hi) (hsrcSlot : fp+srcSlot<w.hi)
    (hdstSlot : fp+dstSlot<w.hi) (hn : n<w.hi) (hs : 257<src) (hd : 257<dst)
    (hsrcLt : src<w.hi) (hdstLt : dst<w.hi) (sep : dst ≤ src ∨ src+n ≤ dst)
    (srcEnd : src+n ≤ w.hi) (dstEnd : dst+n ≤ w.hi)
    (wide : ∀ i, bits (x i) ≤ (w.env 0).width) :
    PRule w (SlideCopy.fromSlots slot srcSlot dstSlot) (SlideCopy.area dst n ∪ {155,161,164,166})
      [reg 3 fp,field fp slot n,field fp srcSlot src,field fp dstSlot dst,⟨src,n,x⟩] [⟨dst,n,x⟩]
      (9+(2+(n*(4+6)+3))) := by
  apply beginP
  refine PFrag.fee (f := 3+(3+(3+(2+(n*(4+6)+3))))) ?_ (by omega)
  adv (loadP w fp slot n 161 hf hslot hn)
  adv (loadP w fp srcSlot src 164 hf hsrcSlot hsrcLt)
  adv (loadP w fp dstSlot dst 166 hf hdstSlot hdstLt)
  stp lastP (copyRuleP w x src dst high hs hd sep srcEnd dstEnd wide)
  · own_reads

/-! ### The frame of the install transaction -/

/-- The step count of the child layout, in the order the layout runs. -/
def childLayoutFee (m d : ℕ) : ℕ :=
  8+(11+(10+(11+(10+(10+(10+(4+(10+(10+(10+(8+(10+(10+(10+(copyCost m d+0)))))))))))))))

/-- The step count of the caller-side frame, in the order the frame runs. -/
def installFrameFee (m d : ℕ) : ℕ := 4+(4+(childLayoutFee m d+(9+(2+(d*(4+6)+3)))))

/-- The child's basis base, as the frame computes it. -/
def childBasisVal (cp : ℕ) : ℕ := cp+96
/-- The child's change base, as the frame computes it. -/
def childChangeVal (cp m d : ℕ) : ℕ := (cp+96)+(m*d+m*d)
/-- The child's coefficient base, as the frame computes it. -/
def childCoeffVal (cp m d : ℕ) : ℕ := ((cp+96)+(m*d+m*d))+((d*d+d*d))
/-- The child's output base, as the frame computes it. -/
def childOutVal (cp m d : ℕ) : ℕ := (((cp+96)+(m*d+m*d))+((d*d+d*d)))+d
/-- The child's descriptor base, as the frame computes it. -/
def childDescVal (cp m d : ℕ) : ℕ := ((((cp+96)+(m*d+m*d))+((d*d+d*d)))+d)+((d*d+d*d))

theorem childBasisVal_eq (cp : ℕ) : childBasisVal cp=SlidePort.basisBase cp := rfl
theorem childChangeVal_eq (cp m d : ℕ) : childChangeVal cp m d=SlidePort.changeBase cp m d := by
  unfold childChangeVal SlidePort.changeBase SlidePort.basisBase SlideCalls.frameWords; ring
theorem childCoeffVal_eq (cp m d : ℕ) : childCoeffVal cp m d=SlidePort.coeffBase cp m d := by
  unfold childCoeffVal SlidePort.coeffBase SlidePort.changeBase SlidePort.basisBase SlideCalls.frameWords; ring
theorem childOutVal_eq (cp m d : ℕ) : childOutVal cp m d=SlidePort.outputBase cp m d := by
  unfold childOutVal SlidePort.outputBase SlidePort.coeffBase SlidePort.changeBase SlidePort.basisBase
    SlideCalls.frameWords; ring
theorem childDescVal_eq (cp m d : ℕ) : childDescVal cp m d=SlidePort.descBase cp m d := by
  unfold SlidePort.descBase childDescVal SlidePort.outputBase SlidePort.coeffBase SlidePort.changeBase
    SlidePort.basisBase SlideCalls.frameWords
  rcases Nat.eq_zero_or_pos d with hd|hd
  · simp [hd] <;> ring
  · have h1 : d*1 ≤ d*d := Nat.mul_le_mul (Nat.le_refl d) (Nat.succ_le_iff.mpr hd)
    rw [max_eq_left (by omega)]
    ring

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
