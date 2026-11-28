import LinftySVP.Layered.Impl.Terminal.ScanCursor
import LinftySVP.Layered.Impl.Terminal.SimulationFrames
import LinftySVP.Layered.Impl.Terminal.EndFuel
import LinftySVP.Layered.Impl.Terminal.AfterNext

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Execution
open Algorithm Structured Model Kit Termination ScanPacket Directory Directory.ModelGroups Seek Search.Terminal
open private Termination.ready_transfer from LinftySVP.Layered.Impl.Terminal.FirstGroupNext

theorem after_begins {x : ScanPacket} {d : Catalog x} {b : Candidate x.a.B} {cash first : ℕ} {m : Memory}
    (fit : x.Fits) (st : LiveData d b cash m) (gs : List (Gr x)) (plan : gs.Sublist (groupsOf x))
    (loc : d.stream.drop first=flatten x gs)
    (begun : GroupCount.Begins x.s x.a.n first x.left.length x.fee x.areas.incumbent (2*x.a.n) (flatten x gs) m) :
    ∃ mode : State x, mode.atMem d b m ∧ mode.events=gs.flatMap (Events.forGroup x) ∧
      21*groupSize x gs+mode.credit ≤ reservation x gs := by
  cases gs with
  | nil =>
    obtain ⟨src,size,tag,off⟩ := begun
    exact ⟨.done,⟨off,st.wallet.base,st.wallet.breakReg,st.wallet.top,src,by rw [vector_length]; exact size,tag,st.current fit⟩,rfl,le_rfl⟩
  | cons gr gs =>
    exact ⟨.setup first gr gs,⟨plan,loc,first_ready x gr gs plan first begun⟩,rfl,reservation_head x gr gs first⟩

theorem state_control {x : ScanPacket} {d : Catalog x} {b : Candidate x.a.B} {m : Memory} (fit : x.Fits)
    (mode : State x) (at_ : mode.atMem d b m) : mode.atMem d b (m.update ctl 1) := by
  have lo := fit.low; have start := fit.spill_limit.1
  cases mode with
  | done =>
    exact ⟨by simpa [Finsupp.update_apply,show ctl=256 by rfl] using at_.1,end_back at_.2 (by omega)⟩
  | setup first gr gs =>
    obtain ⟨p,l,ready⟩ := at_
    exact ⟨p,l,Termination.ready_transfer ready lo⟩
  | pair g i k hi j gs =>
    obtain ⟨linked,heap,high,ticket,addr,rank,sub,after⟩ := at_
    have low := g.tables.low
    exact ⟨linked,heap.keep (fun q lower _ _ => by simp [Finsupp.update_apply,show ctl=256 by rfl,show q≠256 by omega]),
      by simpa [Finsupp.update_apply,show ctl=256 by rfl,show x.s+20≠256 by omega] using high,
      ticket.control,GroupView.addressed_control addr low,rank,sub,after⟩

theorem data_control {x : ScanPacket} {d : Catalog x} {b : Candidate x.a.B} {cash : ℕ} {m : Memory}
    (fit : x.Fits) (st : LiveData d b cash m) : LiveData d b cash (m.update ctl 1) :=
  st.navigation fit ((SameOutside.refl _ _).update (Finset.mem_union_left _ (Finset.mem_union_left _ (by decide : ctl ∈ GroupView.navRegs))) 1)

theorem checked_dispatch {x : ScanPacket} {r : Reduction} {d : Catalog x} (g : View x) (report : Bool)
    {i k : ℕ} {m : Memory} {b : Candidate x.a.B} {cash : ℕ}
    (dom : x.req.domain r) (width : x.req.widthOK) (sz : sized x.w x.a 8 x.req.payload)
    (attached : Attached d g) (fit : x.Fits) (v : LiveData d b cash m) (heap : g.Heap m)
    (next : m (x.s+20)=g.stop) (success : m 25=0) (phase : m (x.s+4)=(if report then 2 else 1))
    (resume : report=true → i ≤ g.lefts.length ∧ k+1 ≤ g.maxRank ∧ m (x.s+24)=((g.first+i : ℕ):ℤ) ∧ m (x.s+25)=(g.position k : ℤ))
    (gs : List (Gr x)) (plan : gs.Sublist (groupsOf x)) (loc : d.stream.drop g.stop=flatten x gs) :
    let a := if report then i else 0
    let j := if report then k+1 else 0
    ∃ (u : Memory) (t : ℕ) (mode : State x) (closed : Bool), Steps x.w terminalNext m u t ∧ SameOutside (footprint x.w) m u ∧
      LiveData d b cash u ∧ mode.atMem d b u ∧
      tailEvents x (g.pairsFrom a j) gs=(if closed then [Events.Event.close] else [])++mode.events ∧
      t+mode.credit ≤ g.potential a j*GroupView.rowCost x.a.n+reservation x gs+61+GroupView.rowCost x.a.n+91 := by
  intro a j
  let xs := d.stream.drop g.stop
  have len : g.stop+xs.length=x.total := by dsimp only [xs]; rw [List.length_drop,d.size]; have := attached.stop; omega
  obtain ⟨env,val⟩ := GroupCount.Priced.original_limits x dom width fit sz d
  have bounds : GroupCount.Priced.Limits x.w g.tables.spill x.a.n (g.stop+xs.length) x.left.length g.storage.records x.fee (GroupCount.Priced.budget x) := by
    rw [attached.spill,attached.records,len]; exact env
  have values : GroupCount.Priced.Values x.w (g.stop+xs.length) (GroupCount.Priced.budget x) xs := len.symm ▸ val g.stop
  have gap := fit.spill_limit; have split := fit.split; have top := fit.parent
  obtain ⟨u,t,run,out⟩ := GroupView.exact_next g report bounds values (by omega : x.areas.incumbent ≤ x.w.hi) heap (attached.remainder v next)
    v.wallet.base (Packet.head v.wallet.packet) attached.spill success (by simpa only [attached.spill] using phase)
    (fun hr => by simpa only [attached.spill] using resume hr)
  change GroupView.ScanOutcome g x.fee x.areas.incumbent xs (g.pairsFrom a j) (g.potential a j*GroupView.rowCost x.a.n+61) t m u at out
  rcases out with ⟨f,ix,rank,hi,right,ticket,addr,cap,list,bill⟩|⟨f,empty,begins,bill⟩
  · rw [attached.spill] at f
    have frame := f.mono (Finset.subset_union_left.trans (navigation_area x fit))
    have live := v.navigation fit (f.mono Finset.subset_union_left)
    have low := fit.low
    have old (q : ℕ) (lo : x.s ≤ q) (off : q ∉ GroupView.mutableSlots x.s) := f q (Finset.notMem_union.mpr ⟨fun hit => by
      have := Finset.mem_range.mp ((by decide : GroupView.navRegs ⊆ Finset.range 257) hit); omega,off⟩)
    have hold := heap.keep (u := u) (fun q lo _ off => by rw [attached.spill] at lo off; exact old _ lo off)
    have nxt := (old (x.s+20) (by omega) (by simp [GroupView.mutableSlots] <;> omega)).trans next
    exact ⟨u,t,.pair g ix rank hi right gs,false,run,frame,live,⟨attached,hold,nxt,ticket,addr,cap,plan,loc⟩,
      by rw [list]; rfl,by change t+(g.potential ix (rank+1)*GroupView.rowCost x.a.n+reservation x gs) ≤ _; omega⟩
  · rw [attached.spill] at f begins
    have live := v.navigation fit f
    have begun : GroupCount.Begins x.s x.a.n g.stop x.left.length x.fee x.areas.incumbent (2*x.a.n) (flatten x gs) u := by
      simpa only [xs,loc,attached.stride] using begins
    obtain ⟨mode,done_,events,price⟩ := after_begins fit live gs plan loc begun
    have look : GroupCount.Priced.firstSize xs=groupSize x gs := by dsimp only [xs]; rw [loc,lookahead x gs plan]
    exact ⟨u,t,mode,true,run,f.mono (navigation_area x fit),live,done_,by rw [empty,events]; rfl,by rw [look] at bill; omega⟩

end LinftySVP.Layered.Main.Impl.Terminal.Execution
