import LinftySVP.Layered.Impl.Terminal.FirstGroupNext

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Model Kit Directory
open private Directory.gateRegs from LinftySVP.Layered.Impl.Terminal.DirectoryOpening
set_option maxRecDepth 6500

def reserved (a : Input) (T : ℕ) := Wcap a.n a.S-(1+T)*overhead a.n a.S

structure Wallet (a : Input) (w : Window) (p : Request a .terminal) (best size left : ℕ) (m : Memory) : Prop where
  base : m 0=w.ptr
  breakReg : m 1=257
  top : m 2=w.hi
  packet : Packet.Stored m w.ptr ((p.payload.length : ℤ)::p.payload)
  child : m (Frame.spill p w)=(childWindow p w (Site.spill p)).ptr
  incumbent : m (Frame.spill p w+1)=best
  sizeReg : m (Frame.spill p w+2)=size
  balance : m (Frame.spill p w+3)=left

def executionBank :=
  Directory.gateRegs ∪ (labelRegs ∪ (headRegs ∪ insert 140 (insert ctl occurrenceBank)) ∪ (Sort.headerRegs ∪ Sort.roundRegs))
    ∪ {3,25,245,ctl}

theorem report_zone {s n l r : ℕ} (lo : 257<s) (i : ℕ)
    (nonreg : i ∉ executionBank) (below : i < (Layout.areas s n l r).records)
    (except : i≠s+14 ∧ i≠s+31 ∧ (i<s+40 ∨ s+44 ≤ i)) : i ∉ reportChanges s n l r := by
  let A := Layout.areas s n l r
  obtain ⟨gap,tmp,masks,mat⟩ := buffer_bounds s n l r
  change s+44 ≤ A.records at gap
  change A.records+2*(l+r)=A.sortTemp at tmp
  change A.sortTemp+2*(l+r)=A.masks at masks
  change A.masks+(l+r) ≤ A.matrices at mat
  change i<A.records at below
  simp only [executionBank,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,not_or] at nonreg
  change i ∉ (Directory.gateRegs ∪ (labelWrites s A.matrices n ∪ (recordWrites A.records A.masks (l+r) ∪
    Sort.changed s A.records A.sortTemp (l+r)))) ∪ {3,25,ctl}
  simp only [labelWrites,recordWrites,labelArea,Sort.changed,Sort.buffers,Finset.mem_union,Finset.mem_insert,
    Finset.mem_singleton,Finset.mem_Ico,not_or]
  rcases nonreg with ⟨⟨gg,⟨la,rh,ctrl,cc,or_⟩,sh,sr⟩,three,tag,addr,control⟩
  exact ⟨⟨gg,⟨la,by omega,by omega⟩,⟨rh,ctrl,cc,or_,by omega,by omega⟩,
    ⟨⟨sh,sr,by omega,by omega⟩,addr,except.1,except.2.1⟩⟩,three,tag,control⟩

def beginBank := ({8,120,ctl}:Finset ℕ) ∪ Directory.gateRegs ∪ (loadWrites GroupCount.openFields ∪
  ({145,4,16,18,25,245,ctl}:Finset ℕ) ∪ GroupCount.groupRegs)

private theorem bank_range : executionBank ⊆ Finset.range 257 ∧ beginBank ⊆ Finset.range 257 := by decide

private theorem special (i : ℕ) (hi : i≤2) : i ∉ executionBank ∧ i ∉ beginBank := by
  interval_cases i <;> decide

end LinftySVP.Layered.Main.Impl.Terminal.Termination
