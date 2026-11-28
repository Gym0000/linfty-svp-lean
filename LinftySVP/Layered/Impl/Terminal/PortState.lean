import LinftySVP.Layered.Impl.Terminal.PortFrame
import LinftySVP.Layered.Impl.Terminal.NextSuccess
import LinftySVP.Layered.Impl.Terminal.GroupHeap

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Directory Search.Terminal Seek
open private Termination.ready_transfer from LinftySVP.Layered.Impl.Terminal.FirstGroupNext

abbrev View (x : ScanPacket) := GroupView x.w x.a.n x.left.length x.right.length
structure Attached {x : ScanPacket} (d : Catalog x) (g : View x) : Prop where
  spill : g.tables.spill=x.s
  records : g.storage.records=d.src
  countBase : g.tables.counts=x.areas.counts
  lhs : g.lhs=x.leftBase
  rhs : g.rhs=x.rightBase
  stride : g.stride=2*x.a.n
  stop : g.stop ≤ x.total
  upper : g.top ≤ x.c.ptr-1

theorem Attached.left_bound {x : ScanPacket} {d : Catalog x} {g : View x} (a : Attached d g) : g.lefts.length ≤ x.total := by
  have h := a.stop; change g.first+g.lefts.length+g.rights.length ≤ x.total at h; omega

theorem Attached.remainder {x : ScanPacket} {d : Catalog x} {g : View x} {m : Memory} {best credit}
    (a : Attached d g) (v : LiveData d best credit m) (next : m (x.s+20)=g.stop) :
    g.Remainder x.fee x.areas.incumbent (d.stream.drop g.stop) m := by
  have len : g.stop+(d.stream.drop g.stop).length=x.total := by rw [List.length_drop,d.size]; have := a.stop; omega
  have total := v.backing.slots (30,x.total) (by simp [Catalog.fields])
  have rate := v.backing.slots (8,x.fee) (by simp [Catalog.fields])
  refine ⟨by simpa only [a.spill] using next,by simpa only [a.spill,len] using total,by simpa only [a.spill] using rate,
    by change m (g.tables.spill+1)=_; rw [a.spill]; exact v.wallet.incumbent,?_⟩
  rw [a.records]; exact v.backing.sorted.drop g.stop

def Setup {x : ScanPacket} (d : Catalog x) (m : Memory) := ∃ (first : ℕ) (head : Radix.Record) (tail : List Radix.Record),
  d.stream.drop first=head::tail ∧ let group_ := GroupCount.front head.key (head::tail)
    GroupCount.Ready x.s x.a.n first group_.length (GroupCount.leftCount x.left.length group_) x.fee m ∧
      0 < group_.length ∧ group_.length ≤ (head::tail).length

def Pending {x : ScanPacket} (d : Catalog x) (m : Memory) := ∃ g : View x, Attached d g ∧ g.Heap m ∧ m (x.s+20)=g.stop ∧ g.Found m

def Active {x : ScanPacket} (d : Catalog x) (m : Memory) :=
  ∃ b left, LiveData d b left m ∧ (Setup d m ∨ Pending d m)

theorem active_flag {x : ScanPacket} {d : Catalog x} {m : Memory} (h : Active d m) : m 4=1 := by
  obtain ⟨_,_,_,set|pending⟩ := h
  · obtain ⟨_,_,_,_,ready,_,_⟩ := set; exact ready.active
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,addr,_⟩ := pending; exact addr.active

theorem active_control {x : ScanPacket} {d : Catalog x} {m : Memory} (fit : x.Fits) (h : Active d m) : Active d (m.update ctl 1) := by
  obtain ⟨b,left,data,mode⟩ := h
  have cc : ctl ∈ GroupView.navWrites x.s ∪ GroupCount.beginWrites x.s := Finset.mem_union_left _ (Finset.mem_union_left _ (by decide : ctl ∈ GroupView.navRegs))
  refine ⟨b,left,data.navigation fit ((SameOutside.refl _ _).update cc 1),?_⟩
  rcases mode with setup|pending
  · obtain ⟨idx,head,tail,eq,ready,pos,cap⟩ := setup
    exact Or.inl ⟨idx,head,tail,eq,Termination.ready_transfer ready fit.low,pos,cap⟩
  · obtain ⟨g,a,heap,nxt,i,k,hi,r,ticket,correct,addr,bnd⟩ := pending
    have high := g.tables.low; have low := fit.low
    have moved := heap.keep (u := m.update ctl 1) (fun j lo _ _ => by simp [Finsupp.update_apply,show ctl=256 by rfl,show j≠256 by omega])
    exact Or.inr ⟨g,a,moved,by simpa [Finsupp.update_apply,show ctl=256 by rfl,show x.s+20≠256 by omega] using nxt,
      i,k,hi,r,ticket.control,correct,GroupView.addressed_control addr high,bnd⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
