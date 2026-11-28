import LinftySVP.Layered.Impl.ReduceBasis.InstallWindowScalars
import LinftySVP.Layered.Impl.ReduceBasis.TopFillQueryMeter

/-! The original frame-level meters, with explicit bounds on every
array access, word read, width accumulator and published debit. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Known reg field params basis coeff fieldWrites)

macro "install_meter_reads" : tactic => `(tactic|
  (slide_read_sources; all_goals first
    | (apply (SlideMemory.park_scalar ..).mpr <;>
        simp [SlideMemory.fieldWrites,SlideDescriptors.bank,MV.widthWrites,MV.locals,MV.billWrites,SlideMemory.ledgerWrites,show ctl=256 from rfl] <;> omega)
    | (apply SlideMemory.park_plane; intro _ _ _;
        simp [SlideMemory.fieldWrites,SlideDescriptors.bank,MV.widthWrites,MV.locals,MV.billWrites,SlideMemory.ledgerWrites,show ctl=256 from rfl] at *; omega)
    | (apply SlideMemory.parkCoeff; intro _ _ _;
        simp [SlideMemory.fieldWrites,SlideDescriptors.bank,MV.widthWrites,MV.locals,MV.billWrites,SlideMemory.ledgerWrites,show ctl=256 from rfl] at *; omega)))
macro "install_meter_writes" : tactic => `(tactic|
  (intro i h; simp [SlideMemory.fieldWrites,SlideDescriptors.bank] at h ⊢; omega))

set_option hygiene false in local macro "adv₃ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· glue_reads); (· glue_writes)))
theorem basicLoadsP (w : Window) (fp ms ds ps m d p : ℕ) (hf : 257 < fp)
    (sm : fp+ms < w.hi) (sd : fp+ds < w.hi) (sp : fp+ps < w.hi)
    (hm : m < w.hi) (hd : d < w.hi) (hp : p < w.hi) :
    Top.PRule w (SlideWorkspace.basic ms ds ps) {155,160,161,164}
      (params fp ms ds ps m d p) [reg 160 m,reg 161 d,reg 164 p] 9 := by
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+0))) ?_ (by omega)
  adv₃ (Top.loadP w fp ms m 160 hf sm hm)
  adv₃ (Top.loadP w fp ds d 161 hf sd hd)
  adv₃ (Top.loadP w fp ps p 164 hf sp hp)
  exact Top.finishP (by glue_reads)

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· install_meter_reads); (· install_meter_writes)))
theorem matrixMeterP (w : Window) {m d} (B : Mat m d) (fp ms ds ps os p : ℕ)
    (hf : 257 < fp) (hp : 257 < p) (hm : m < w.hi) (hd : d < w.hi) (pHi : p < w.hi)
    (sm : fp+ms < w.hi) (sd : fp+ds < w.hi) (sp : fp+ps < w.hi) (so : fp+os < w.hi)
    (last : p+2*(m*d) ≤ w.hi) (wide : (width B).size ≤ (w.env 0).width)
    (words : ∀ i j, Rational.Width (B i j) (w.env 0).width) :
    Top.PRule w (SlideWorkspace.basisWidth ms ds ps os) (fieldWrites fp os)
      (params fp ms ds ps m d p++[basis p B]) [field fp os (width B)]
      (3+(9+(1+(SlideMemory.matrixFee m d (width B)+(3+0))))) := by
  apply Top.beginP
  adv (constantsP w (by omega))
  adv (basicLoadsP w fp ms ds ps m d p hf sm sd sp hm hd pHi)
  have stride := addWordsP w 162 161 161 d d (by omega) (Top.bitsBelow hd) (Top.bitsBelow hd)
  rw [show d+d=2*d by omega] at stride
  adv stride
  apply Top.advanceP (Top.fillMatrixMeterP w B p hp last hm hd wide (fun i j => ⟨(words i j).num,(words i j).den⟩))
  · install_meter_reads
  · intro i h
    have : MV.widthWrites ⊆ SlideDescriptors.bank := by decide
    exact Finset.mem_insert_of_mem (this h)
  adv (storeWordP w fp os (width B) 152 (by decide) hf so wide)
  exact Top.finishP (by install_meter_reads)

theorem vectorMeterP (w : Window) {d} (z : Coeff d) (fp ds ps os p : ℕ)
    (hf : 257 < fp) (hp : 257 < p) (hd : d < w.hi) (pHi : p < w.hi)
    (sd : fp+ds < w.hi) (sp : fp+ps < w.hi) (so : fp+os < w.hi)
    (last : p+d ≤ w.hi) (wide : (zwidth z).size ≤ (w.env 0).width)
    (words : ∀ i, bits (z i) ≤ (w.env 0).width) :
    Top.PRule w (SlideWorkspace.coeffWidth ds ps os) (fieldWrites fp os)
      [reg 3 fp,field fp ds d,field fp ps p,coeff p z] [field fp os (zwidth z)]
      (3+(3+(3+(SlideMemory.vectorFee d (zwidth z)+(3+0))))) := by
  apply Top.beginP
  adv (constantsP w (by omega))
  adv (Top.loadP w fp ds d 161 hf sd hd)
  adv (Top.loadP w fp ps p 170 hf sp pHi)
  apply Top.advanceP (Top.fillVectorMeterP w z p hp last wide words)
  · install_meter_reads
  · intro i h
    have : insert 139 (MV.locals 67) ⊆ SlideDescriptors.bank := by decide
    exact Finset.mem_insert_of_mem (this h)
  adv (storeWordP w fp os (zwidth z) 139 (by decide) hf so wide)
  exact Top.finishP (by install_meter_reads)

end LinftySVP.Layered.Main.Impl.ReduceBasis.InstallWindow
