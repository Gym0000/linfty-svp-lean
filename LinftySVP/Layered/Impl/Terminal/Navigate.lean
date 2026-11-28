import LinftySVP.Layered.Impl.Terminal.SeekProgram
import LinftySVP.Layered.Impl.Terminal.SeekSetup
import LinftySVP.Layered.Impl.Terminal.PaidLight

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Model Kit Termination Directory Search.Terminal

variable {w : Window} {n L R : ℕ}
def navRegs := ({8,120,ctl}:Finset ℕ) ∪ phaseRegs ∪ {140,141,145,151,245} ∪ entryRegs ∪ scanBank
def navWrites (s : ℕ) := navRegs ∪ mutableSlots s

def Scheduled (d : GroupView w n L R) (fee dst : ℕ) (xs : List Radix.Record) (m u : Memory) : Prop :=
  (SameOutside (navWrites d.tables.spill) m u ∧ Found d u) ∨
    (SameOutside (navWrites d.tables.spill ∪ GroupCount.beginWrites d.tables.spill) m u ∧
      GroupCount.Begins d.tables.spill n d.stop L fee dst d.stride xs u)

theorem Scheduled.prepend {d : GroupView w n L R} {fee dst xs m v u} (f : SameOutside (navWrites d.tables.spill) m v)
    (h : Scheduled d fee dst xs v u) : Scheduled d fee dst xs m u := by
  rcases h with ⟨g,found⟩|⟨g,ready⟩
  · exact Or.inl ⟨f.trans g,found⟩
  · exact Or.inr ⟨(f.mono Finset.subset_union_left).trans g,ready⟩

theorem Scheduled.control {d : GroupView w n L R} {fee dst xs m u} (h : Scheduled d fee dst xs m u) :
    Scheduled d fee dst xs m (u.update ctl 1) := by
  have in_ : ctl ∈ navWrites d.tables.spill := Finset.mem_union_left _ (by decide : ctl ∈ navRegs)
  rcases h with ⟨g,i,k,hi,r,ticket,correct,addr,bnd⟩|⟨g,ready⟩
  · exact Or.inl ⟨g.update in_ 1,i,k,hi,r,ticket.control,correct,addressed_control addr d.tables.low,bnd⟩
  · exact Or.inr ⟨g.update (Finset.mem_union_left _ in_) 1,begins_back ready d.tables.low⟩

theorem navigated {d : GroupView w n L R} {fee dst xs m u} (h : Result d fee dst xs m u) : Scheduled d fee dst xs m u := by
  have bank (s : ℕ) : seekWrites s ⊆ navWrites s := Finset.union_subset
    ((by decide : entryRegs ⊆ navRegs).trans Finset.subset_union_left)
    (Finset.union_subset_union (by decide : scanBank ⊆ navRegs) (Finset.Subset.refl _))
  rcases h with ⟨f,v⟩|⟨f,v⟩
  · exact Or.inl ⟨f.mono (bank _),v⟩
  · exact Or.inr ⟨f.mono (Finset.union_subset_union (bank _) (Finset.Subset.refl _)),v⟩

theorem Remainder.dynamic {d : GroupView w n L R} {fee dst xs m v} (h : Remainder d fee dst xs m)
    (same : ∀ j, d.tables.spill ≤ j → j ∉ mutableSlots d.tables.spill → v j=m j) : Remainder d fee dst xs v := by
  have before := d.tables.before
  have fields (k : ℕ) (short : k=20 ∨ k=30 ∨ k=8 ∨ k=1) := same (d.tables.spill+k) (by omega) (by simp [mutableSlots]; omega)
  exact ⟨(fields 20 (by decide)).trans h.next,(fields 30 (by decide)).trans h.total,(fields 8 (by decide)).trans h.rate,
    (fields 1 (by decide)).trans h.incumbent,h.records.keep (fun j lo _ => same j (by omega) (by simp [mutableSlots]; omega))⟩

theorem after_positions (d : GroupView w n L R) (T : ℕ) {m v : Memory} {i k fee dst : ℕ} {xs : List Radix.Record} {stage : Text} {cost : ℕ}
    (h : Heap d m) (suffix : Remainder d fee dst xs m) (r : Bootstrap.Restored d.tables.spill m)
    (run : FuelPath stage m v cost) (f : SameOutside (NoPairs.setupWrites d.tables.spill) m v)
    (iBound : i ≤ d.lefts.length) (kBound : k ≤ d.maxRank) (leftCap : d.lefts.length ≤ T) (rightCap : R ≤ T) (tailCap : xs.length ≤ T)
    (row : v (d.tables.spill+24)=((d.first+i : ℕ):ℤ)) (pos : v (d.tables.spill+25)=(d.position k : ℤ)) :
    ∃ u j, FuelPath (.seq stage Machine.seek) m u j ∧ j ≤ cost+seekFuel n T ∧ Scheduled d fee dst xs m u := by
  let s := d.tables.spill
  have low : 257 < s := d.tables.low
  have scoped_ : NoPairs.setupWrites s ⊆ navWrites s := Finset.union_subset_union (by decide : ({140,141,145,151,245}:Finset ℕ) ⊆ navRegs)
    (by intro j hj; simp only [mutableSlots,Finset.mem_insert,Finset.mem_singleton] at hj ⊢; tauto)
  have change_ (j : ℕ) (lo : s ≤ j) (off : j ∉ mutableSlots s) := f j (by
    simp only [NoPairs.setupWrites,mutableSlots,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at off ⊢; omega)
  have fields := h.keep (fun j lo _ off => change_ j lo off)
  have cut := suffix.dynamic change_
  have reg (j : ℕ) (range : 240 ≤ j ∧ j ≤ 244) := f j (by simp [NoPairs.setupWrites]; omega)
  have newRegs : Bootstrap.Restored s v := ⟨(reg 240 (by decide)).trans r.zero,(reg 241 (by decide)).trans r.one,
    (reg 242 (by decide)).trans r.two,(reg 243 (by decide)).trans r.three,(reg 244 (by decide)).trans r.spill⟩
  obtain ⟨u,k,seek,b,done_⟩ := seek_program d T fields cut newRegs iBound kBound leftCap rightCap tailCap row pos
  exact ⟨u,_,run.seq seek,by omega,(navigated done_).prepend (f.mono scoped_)⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
