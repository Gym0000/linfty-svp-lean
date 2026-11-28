import LinftySVP.Layered.Impl.ReduceBasis.ShortPageProjection
import LinftySVP.Layered.Impl.ReduceBasis.TopFillLoop
import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowScalars

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideAsk
open private SlideAsk.startRegs from LinftySVP.Layered.Impl.ReduceBasis.SlideAskPrepare

/-- Identify the frame, result and charge of a public path with the
independently certified return on exactly the same initial memory. -/
theorem recoverPaid {w t D P Q fee} (model : Paid t D P Q fee)
    (path : ∀ u, P u → ∃ v k, Steps w t u v k) : Top.PFrag w t D P Q fee := by
  obtain ⟨b,run⟩ := model
  intro u hu
  obtain ⟨v,k,st⟩ := path u hu
  obtain ⟨z,j,ref,pay,fr,out⟩ := run b.window b.fits_window u hu
  obtain rfl : v=z := uniqueMemory st ref
  exact ⟨v,k,st,(SlideFuel.count_unique st ref).le.trans pay,fr,out⟩

set_option hygiene false in local macro "adv₃ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· kcopy_reads); (· kcopy_writes)))
/-- A copy destination may be held in slot 51 of the 96-word ask frame. -/
theorem copyAskPlaneP (w : Window) {m d} (A : Mat m d) (fp ms ds ss ts src dst : ℕ) (hf : 257<fp) (hs : 257<src)
    (hd : 257<dst) (apart : src+2*(m*d) ≤ fp+48 ∨ fp+48<src) (si : ss≠48) (di : ts≠48)
    (sep : dst ≤ src ∨ src+2*(m*d) ≤ dst) (slots : fp+96<w.hi) (hms : ms<96) (hds : ds<96)
    (hss : ss<96) (hts : ts<96) (mb : m<w.hi) (db : d<w.hi)
    (srcEnd : src+2*(m*d) ≤ w.hi) (dstEnd : dst+2*(m*d) ≤ w.hi) (srcLt : src<w.hi) (dstLt : dst<w.hi)
    (wide : ∀ i, bits (SlideWire.word A i) ≤ (w.env 0).width) :
    Top.PRule w (SlideMatrices.copyMat ms ds ss ts) (SlideMemory.copyWrites fp dst (2*(m*d)))
      [reg 3 fp,field fp ms m,field fp ds d,field fp ss src,field fp ts dst,basis src A] [basis dst A]
      (11+(3+(3+(3+((2+(2*(m*d)*(4+6)+3))+0))))) := by
  apply Top.beginP
  adv₃ (Top.PFrag.weaken (Top.twoWordsP w fp 48 ms ds m d hf (by omega) (by omega) (by omega) mb db (by omega))
    (P' := Known [reg 3 fp,field fp ms m,field fp ds d]) (Q' := Known [field fp 48 (2*(m*d))])
    (fun _ h => h) (fun _ _ _ _ h => by rw [two_mul]; exact h) (fun _ h => h) le_rfl)
  adv₃ (Top.loadP w fp 48 (2*(m*d)) 161 hf (by omega) (by omega))
  adv₃ (Top.loadP w fp ss src 164 hf (by omega) (by omega))
  adv₃ (Top.loadP w fp ts dst 166 hf (by omega) (by omega))
  have cr : Top.PRule w SlideCopy.code (SlideCopy.area dst (2*(m*d)))
      [reg 161 (2*(m*d)),reg 164 src,reg 166 dst,basis src A] [basis dst A] (2+(2*(m*d)*(4+6)+3)) :=
    Kern.copyRuleP' w (SlideWire.word A) src dst (by omega) hs hd sep srcEnd dstEnd wide
  adv₃ cr
  exact Top.finishP (by kcopy_reads)

theorem startAskP (w : Window) (fp rp dst p m d : ℕ) (hf : 257<fp)
    (frame : fp<w.hi) (hr : rp<w.hi) (hd : dst<w.hi) (hm : m<w.hi)
    (rank : 2*d<w.hi) (last : p+2*(m*d)<w.hi) :
    Top.PRule w (Layered.block SlideAsk.enterOps) direct
      [reg 3 fp,reg 140 rp,reg 4 dst,reg 5 p,reg 6 m,reg 7 d]
      (reg 8 fp::callRegs rp dst p m d++rankRegs p m d) 12 := by
  apply Top.fillBlockP _ _ (PhysicalRule.uniform (SlideAsk.startRegs fp rp dst p m d))
  intro u h
  simp only [known_cons,known_nil,and_true,reg,scalar_holds] at h
  obtain ⟨fp₀,rp₀,dst₀,p₀,m₀,d₀⟩ := h
  simp [SlideAsk.enterOps,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
    memoryAddresses,operands,Finsupp.update_apply,fp₀,rp₀,p₀,m₀,d₀]
  (repeat' apply And.intro) <;> first
    | omega
    | exact Top.abBelow (by omega)
    | exact Top.bitsBelow (by omega)
    | (rw [← Nat.cast_add]; exact Top.bitsBelow (by omega))
    | (rw [← Nat.cast_add,← Nat.cast_mul]; exact Top.bitsBelow (by nlinarith))

structure LowFits (w : Window) (x : Low) : Prop where
  r4 : x.r4.size ≤ (w.env 0).width
  r5 : x.r5.size ≤ (w.env 0).width
  r6 : x.r6.size ≤ (w.env 0).width
  r7 : x.r7.size ≤ (w.env 0).width
  r8 : x.r8.size ≤ (w.env 0).width
  r9 : x.r9.size ≤ (w.env 0).width

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· slide_reads); (· intro i h; slide_save_bounds)))
theorem saveLowP (w : Window) (fp start : ℕ) (x : Low) (hf : 257<fp)
    (loc : fp+start+5 < w.hi) (wide : LowFits w x) :
    Top.PRule w (seqs (saves start)) (saveArea fp start) (reg 3 fp::x.regs) (x.fields fp start) 18 := by
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+(3+(3+(3+0)))))) ?_ le_rfl
  adv (InstallWindow.storeWordP w fp start x.r4 4 (by decide) hf (by omega) wide.r4)
  adv (InstallWindow.storeWordP w fp (start+1) x.r5 5 (by decide) hf (by omega) wide.r5)
  adv (InstallWindow.storeWordP w fp (start+2) x.r6 6 (by decide) hf (by omega) wide.r6)
  adv (InstallWindow.storeWordP w fp (start+3) x.r7 7 (by decide) hf (by omega) wide.r7)
  adv (InstallWindow.storeWordP w fp (start+4) x.r8 8 (by decide) hf (by omega) wide.r8)
  adv (InstallWindow.storeWordP w fp (start+5) x.r9 9 (by decide) hf (by omega) wide.r9)
  exact Top.finishP (by slide_reads)

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· slide_reads); (· decide)))
theorem restoreLowP (w : Window) (fp start : ℕ) (x : Low) (hf : 257<fp)
    (loc : fp+start+5 < w.hi) (wide : LowFits w x) :
    Top.PRule w (seqs (loads start)) restoreArea (reg 3 fp::x.fields fp start) x.regs 18 := by
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+(3+(3+(3+0)))))) ?_ le_rfl
  adv₂ (InstallWindow.loadWordP w fp start x.r4 4 hf (by omega) wide.r4)
  adv₂ (InstallWindow.loadWordP w fp (start+1) x.r5 5 hf (by omega) wide.r5)
  adv₂ (InstallWindow.loadWordP w fp (start+2) x.r6 6 hf (by omega) wide.r6)
  adv₂ (InstallWindow.loadWordP w fp (start+3) x.r7 7 hf (by omega) wide.r7)
  adv₂ (InstallWindow.loadWordP w fp (start+4) x.r8 8 hf (by omega) wide.r8)
  adv₂ (InstallWindow.loadWordP w fp (start+5) x.r9 9 hf (by omega) wide.r9)
  exact Top.finishP (by slide_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
