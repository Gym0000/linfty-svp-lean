import LinftySVP.Layered.Impl.Terminal.SimulationFrames
import LinftySVP.Layered.Impl.Terminal.BranchFrame

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Directory Heavy.Builder Seek.GroupView

def buildCost {x : ScanPacket} (g : View x) := if g.light then 25 else stageSteps x.a.n g.rights.length+27

theorem exact_build (s : Image) (own : Installed s) {x : ScanPacket} {d : Catalog x} {g : View x}
    {m : Memory} {b : Candidate x.a.B} {credit : ℕ} (fit : x.Fits) (data : LiveData d b credit m)
    (attached : Attached d g) (seeds : g.Inputs m) (active : m 3=1) (phase : m (x.s+4)=1) (next : m (x.s+20)=g.stop) :
    ∃ u k, Steps x.w (livePart s) m u k ∧ k ≤ buildCost g ∧ SameOutside (footprint x.w) m u ∧
      LiveData d b credit u ∧ g.Heap u ∧ u 25=0 ∧ u (x.s+4)=1 ∧ u (x.s+20)=g.stop := by
  have cell := attached.spill
  have cover := build_area fit attached
  have cap := fit.spill_limit; have low := fit.low; have split := fit.split; have hi := fit.parent
  have run : ∃ u k, Steps x.w (livePart s) m u k ∧ k ≤ buildCost g ∧ SameOutside (footprint x.w) m u := by
    cases mode : g.light with
    | true =>
      have lit : m (x.s+26)=1 := by simpa only [cell,bit,mode,if_true,Nat.cast_one] using seeds.style
      obtain ⟨u,body,f,_⟩ := paid_light s own data.wallet.base (Packet.head data.wallet.packet) phase lit active (by change x.s+26 < x.w.hi; omega)
      exact ⟨u,25,body,by simp [buildCost,mode],f.mono (Finset.subset_union_left.trans cover)⟩
    | false =>
      have lit : m (g.tables.spill+26)=0 := by simpa only [bit,mode,Bool.false_eq_true,if_false,Nat.cast_zero] using seeds.style
      obtain ⟨u,k,body,price,f,_⟩ := paid_heavy s own g.tables g.rightMask g.rightUnique g.dimension data.wallet.base (Packet.head data.wallet.packet)
        cell (cell.symm ▸ phase) lit active seeds.slots seeds.right
      exact ⟨u,k,body,by simpa [buildCost,mode] using price,f.mono cover⟩
  obtain ⟨u,k,physical,bnd,frame⟩ := run
  obtain ⟨u',_,ref_,_,post⟩ := group_live s own fit data attached seeds active phase next
  have eq := ReduceBasis.ArrayKernel.uniqueMemory physical ref_
  exact ⟨u,k,physical,bnd,frame,eq.symm ▸ post⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
