import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallFinish

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
open Algorithm Structured Kit C5 MV SlideSteps
open ArrayKernel (Represents)
open ArrayAudit (facts)
open SlideMemory (Known reg field change PhysicalRule)

def top {m d} (a : SlidePort.Args m d) (fp : ℕ) := ceiling (bufferStart (SlidePort.scratchBase fp a .install) m d) m d

def Post {m d} (a : SlidePort.Args m d) (fp : ℕ) (u : Memory) :=
  u 3=(fp : ℤ) ∧ u (fp+10)=(SlidePort.outputBase fp m d : ℤ) ∧
  SlidePort.decode .install fp d (SlidePort.descBase fp m d) 0 u=C5.install a.basis a.coeff ∧
  u (fp+14)=(SlidePort.descBase fp m d : ℤ) ∧ u (fp+15)=(SlidePort.dataBase fp a .install : ℤ)

theorem observe {m d} (a : SlidePort.Args m d) (fp : ℕ) {u : Memory} (h : Known (resultWords a fp) u) : Post a fp u := by
  let out := SlidePort.outputBase fp m d
  let R := C5.tidy a.basis (finalChange a)
  simp only [resultWords,SlideMemory.known_cons,SlideMemory.known_nil,and_true,reg,field,SlideMemory.scalar_holds] at h
  obtain ⟨ptr,pos,bill,pk,log,data,n,words⟩ := h
  have stored := SlideWire.toPairs (SlideWire.changeGrid R.out) out u words
  have result : SlidePort.readChange u out d=R.out := by funext i j; exact (stored j i).num.trans (Rat.num_intCast _)
  refine ⟨ptr,pos,?_,log,data⟩
  rw [install_model]
  change u (fp+10)=(out : ℤ) at pos
  simp only [SlidePort.decode,SlidePort.Entry.value,pos,n,bill,pk,Int.toNat_natCast,
    Nat.sub_zero,List.range_zero,List.map_nil,result]
  rfl

theorem within {m d} (a : SlidePort.Args m d) (fp : ℕ) (hp : 257<fp) :
    let cp := SlidePort.scratchBase fp a .install
    let E := region fp (top a fp)
    (denseArea fp cp d ∪ projectionArea a fp hp)⊆E ∧ SlideMemory.feeWrites fp⊆E := by
  intro cp E
  let p := bufferStart cp m d
  obtain ⟨fb,bz,zo,oc⟩ := seedRoom a fp
  change SlidePort.outputBase fp m d+2*(d*d) ≤ cp at oc
  obtain ⟨cu,ux,xt,tl,le,ew⟩ := offsets cp m d
  change embedded cp m d+2*(d*d)=p at ew
  have top₁ : LLL.limit p m d ≤ top a fp := le_max_left ..
  have bl : SlideBlock.limit p m d (d-1) ≤ top a fp := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have ⟨pr,ru,ut⟩ := SlideMemory.numericalRoom p m d
  constructor <;> intro i hh
  all_goals simp only [E,denseArea,control,projectionArea,SlideMemory.applyArea,multiplicationRoom,SlideMemory.blockArea,
    SlideFrameCopy.external,SlideFrame.area,SlideFrame.regs,SlideCalls.frameWords,SlideMemory.feeWrites,SlideMemory.meterWrites,
    SlideDescriptors.bank,region,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,show ctl=256 from rfl] at hh ⊢
  all_goals dsimp only [p,cp] at *; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideInstall
