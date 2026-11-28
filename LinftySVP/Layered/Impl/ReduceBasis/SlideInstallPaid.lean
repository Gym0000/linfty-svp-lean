import LinftySVP.Layered.Impl.ReduceBasis.SlideLink
import LinftySVP.Layered.Impl.ReduceBasis.SlideLoad
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallSeed

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open ArrayAudit (facts)
open SlideFrame (At)

def setupTexts := allocations.map SlideFrame.Action.text ++
  [SlideWorkspace.get 1 50,SlideWorkspace.get 4 51,SlideWorkspace.get 19 52]
def setupFee := (SlideStraightCost.price (seqs setupTexts)).getD 0

theorem setup_count : SlideStraightCost.price (seqs setupTexts)=some setupFee ∧ setupFee ≤ 4096 := by decide

private theorem prep {m d} (a : SlidePort.Args m d) (fp : ℕ) (hp : 257 < fp) :
    let zp := SlidePort.coeffBase fp m d
    let cp := SlidePort.scratchBase fp a .install
    SlideSteps.Fragment (seqs setupTexts) (control fp cp d) (Represents (facts (SlidePort.seed fp a .install)))
      (fun u => u 50=(d : ℤ) ∧ u 51=(zp : ℤ) ∧ u 52=(cp : ℤ) ∧ Data a.coeff zp u) := by
  intro zp cp
  let h := initialFields m d zp cp
  let out := (SlideFrame.actions allocations).eval h
  let P (u : Memory) := At fp out u ∧ Data a.coeff zp u
  let D := control fp cp d
  let args : List SlideLoad.Arg := [⟨1,50,d⟩,⟨4,51,zp⟩,⟨19,52,cp⟩]
  have hz : fp+SlideCalls.frameWords ≤ zp := by dsimp [zp,SlidePort.coeffBase,SlidePort.changeBase,SlidePort.basisBase]; omega
  have hh : h 0=some (m : ℤ) ∧ h 1=some (d : ℤ) ∧ h 4=some (zp : ℤ) ∧ h 11=some (cp : ℤ) := ⟨rfl,rfl,rfl,rfl⟩
  have alloc := allocationReady m d cp hh.1 hh.2.1 hh.2.2.2
  have addr := addresses m d cp hh.1 hh.2.1 hh.2.2.2
  have parked {u v : Memory} (fr : SameOutside (SlideFrame.area fp) u v) (data : Data a.coeff zp u) : Data a.coeff zp v := by
    intro i; exact (fr _ (by simp [SlideFrame.area,SlideFrame.regs,show ctl=256 from rfl]; omega)).trans (data i)
  have valid : ∀ r∈args, 10 ≤ r.reg.val ∧ r.reg.val≠155 := by
    intro r hr
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> norm_num
  have inc : SlideLoad.writes args⊆D := by
    intro i hi; simp [args,SlideLoad.writes,SlideLoad.dests,D,control] at *; omega
  apply Fragment.weaken (P' := Represents (facts (SlidePort.seed fp a .install))) _ (fun u src => fromSeed a fp hp u src) (fun _ => id)
  apply prepend allocations hp h alloc _ (Finset.subset_union_left.trans Finset.subset_union_left) _ _ parked
  apply SlideLoad.continueWith args hp valid (by simp [args]) .skip D inc P
  · intro u hu
    refine ⟨hu.1.pointer,?_⟩
    intro r hr; simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact hu.1.values _ _ addr.2.1
    · exact hu.1.values _ _ (addr.2.2.1.trans hh.2.2.1)
    · exact hu.1.values _ _ addr.2.2.2.2.1
  · intro u v fr hu
    have f : ∀ (i : ℕ), (i=3 ∨ 257 < i) → v i=u i := by
      intro i hi; exact fr _ (by simp [args,SlideLoad.writes,SlideLoad.dests]; omega)
    exact ⟨⟨(f 3 (Or.inl rfl)).trans hu.1.pointer,hp,
      fun i z h => (f _ (Or.inr (by omega))).trans (hu.1.values i z h)⟩,fun i => (f _ (Or.inr (by omega))).trans (hu.2 i)⟩
  · apply (SlideSwitch.skip _ _).weaken (fun _ h => h)
    rintro u ⟨hu,r⟩
    exact ⟨r _ (by simp [args] : (⟨1,50,(d : ℤ)⟩ : SlideLoad.Arg)∈args),
      r _ (by simp [args] : (⟨4,51,(zp : ℤ)⟩ : SlideLoad.Arg)∈args),
      r _ (by simp [args] : (⟨19,52,(cp : ℤ)⟩ : SlideLoad.Arg)∈args),hu.2⟩

def prefixFee {d} (z : Coeff d) := setupFee+Completion.stepBound d (Completion.magnitude z).size

theorem paidFromSeed {m d} (a : SlidePort.Args m d) (fp : ℕ) (hp : 257 < fp) :
    let zp := SlidePort.coeffBase fp m d
    let cp := SlidePort.scratchBase fp a .install
    let h := initialFields m d zp cp
    Paid prefixCode (control fp cp d) (Represents (facts (SlidePort.seed fp a .install)))
      (fun v => At fp ((SlideFrame.actions allocations).eval h) v ∧
        Data a.coeff zp v ∧ Columns.Stored v cp (C5.completion a.coeff)) (prefixFee a.coeff) := by
  intro zp cp h
  let P (u : Memory) := u 50=(d : ℤ) ∧ u 51=(zp : ℤ) ∧ u 52=(cp : ℤ) ∧ Data a.coeff zp u
  have hz : 257 < zp := by dsimp [zp,SlidePort.coeffBase,SlidePort.changeBase,SlidePort.basisBase]; omega
  have sep : zp+d ≤ cp := by
    dsimp [cp,zp,SlidePort.scratchBase,SlidePort.dataBase,SlidePort.descBase,SlidePort.outputBase,SlidePort.Entry.slots]; omega
  let D := control fp cp d
  obtain ⟨b,ret⟩ := completion a.coeff zp cp hz sep
  have tail : Paid (.seq Completion.code .skip) D P (fun u => Columns.Stored u cp (C5.completion a.coeff))
      (Completion.stepBound d (Completion.magnitude a.coeff).size) := by
    refine ⟨b,fun w fit u hu => ?_⟩
    obtain ⟨v,k,st,bd,fr,g⟩ := ret w fit u hu
    exact ⟨v,k+0,st.seq (Steps.skip w v),by omega,fr.mono (by intro i hi; simp [D,control,Completion.writes,show ctl=256 from rfl] at *; omega),g⟩
  have physical := SlideLink.paid setupTexts (.seq Completion.code .skip) (SlideStraightCost.paid (prep a fp hp) setup_count.1) tail
  exact physical.result (runFromSeed a fp hp)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
