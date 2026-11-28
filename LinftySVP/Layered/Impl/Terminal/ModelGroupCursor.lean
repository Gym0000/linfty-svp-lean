import LinftySVP.Layered.Impl.Terminal.ModelGroupReads
import LinftySVP.Layered.Impl.Terminal.GroupBeginChecked
import LinftySVP.Layered.Impl.Terminal.GroupSeed

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.ModelGroups
open Algorithm Structured Model Kit Termination Search.Terminal Moments

theorem first_slice (x : ScanPacket) (g : Gr x) (gs : List (Gr x)) (plan : (g::gs).Sublist (groupsOf x)) :
    ∃ h tl, flatten x (g::gs)=h::tl ∧ h.key=(g.label : ℤ) ∧ GroupCount.front h.key (h::tl)=items x g := by
  have mem := plan.subset List.mem_cons_self
  obtain ⟨h,front,eq⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp (not_empty x mem))
  have key := homogeneous x mem h (eq.symm ▸ List.mem_cons_self)
  have list : flatten x (g::gs)=h::(front++flatten x gs) := by simp only [flatten,List.flatMap_cons,eq,List.cons_append]
  exact ⟨h,_,list,key,by rw [key,← list]; exact physical_front x g gs plan⟩

def groupSize (x : ScanPacket) (gs : List (Gr x)) := match gs with | [] => 0 | g::_ => (items x g).length

theorem lookahead (x : ScanPacket) (gs : List (Gr x)) (plan : gs.Sublist (groupsOf x)) :
    GroupCount.Priced.firstSize (flatten x gs)=groupSize x gs := by
  cases gs with
  | nil => rfl
  | cons g gs =>
    obtain ⟨h,tl,eq,_,front⟩ := first_slice x g gs plan
    simp only [groupSize,eq,GroupCount.Priced.firstSize,front]

def Ready (x : ScanPacket) (g : Gr x) (first : ℕ) (m : Memory) :=
  GroupCount.Ready x.s x.a.n first (items x g).length (leftIds g).length x.fee m

theorem first_ready (x : ScanPacket) (g : Gr x) (gs : List (Gr x)) (plan : (g::gs).Sublist (groupsOf x)) (first : ℕ) {m : Memory}
    (h : GroupCount.Begins x.s x.a.n first x.left.length x.fee x.areas.incumbent (2*x.a.n) (flatten x (g::gs)) m) :
    Ready x g first m := by
  obtain ⟨head,tl,eq,_,front⟩ := first_slice x g gs plan
  rw [eq] at h
  have core := h.1
  rw [front,count_left x (plan.subset List.mem_cons_self)] at core
  exact core

theorem reflected_group {x : ScanPacket} (d : x.Catalog) {m b credit} (live : ScanPacket.LiveData d b credit m)
    (fit : x.Fits) (truth : ∀ i, (d.masks i).val=Occurrences.mask x i) (first : ℕ)
    (gr : Gr x) (gs : List (Gr x)) (plan : (gr::gs).Sublist (groupsOf x)) (eq : d.stream.drop first=flatten x (gr::gs))
    (ready : Ready x gr first m) :
    ∃ g : ScanPacket.View x, ScanPacket.Attached d g ∧ g.Inputs m ∧ Represents x g gr ∧ m (x.s+20)=g.stop ∧
      g.first=first ∧ g.stop=first+(items x gr).length ∧ d.stream.drop g.stop=flatten x gs := by
  have mem := plan.subset List.mem_cons_self
  obtain ⟨head,tl,parts,_,front⟩ := first_slice x gr gs plan
  have take : GroupCount.Ready x.s x.a.n first (GroupCount.front head.key (head::tl)).length
      (GroupCount.leftCount x.left.length (GroupCount.front head.key (head::tl))) x.fee m := by
    rw [front,count_left x mem]; exact ready
  obtain ⟨g,a,h,nxt,mode⟩ := ScanPacket.group_seed d live fit first head tl (eq.trans parts) take
  have light : g.light=decide (gr.members.length ≤ threshold x.a.n) := by simpa only [front,items,List.length_map] using mode
  have reads := slice_reads x live.backing gr mem first (flatten x gs) eq
  have valid := represented x live.backing truth gr mem first reads g a h ready.group_ light
  have start : g.first=first := Int.ofNat_inj.mp ((a.spill ▸ h.start).symm.trans ready.group_.start)
  have last : g.stop=first+(items x gr).length := Int.ofNat_inj.mp (nxt.symm.trans ready.group_.next)
  have tail : d.stream.drop g.stop=flatten x gs := by
    rw [last,← List.drop_drop,eq]
    change ((items x gr)++flatten x gs).drop (items x gr).length=flatten x gs
    simp
  exact ⟨g,a,h,valid,nxt,start,last,tail⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.ModelGroups
