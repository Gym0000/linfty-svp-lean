import LinftySVP.Layered.Impl.Terminal.PortState

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Directory Search.Terminal Seek

def Stopped (x : ScanPacket) (m : Memory) := m 4=0 ∧ ∃ (b : Candidate x.a.B) (tag : ℤ),
  End.Input x.w x.areas.incumbent (wordsV b.val) tag m

def Decision {x : ScanPacket} (d : Catalog x) (left : ℕ) (m : Memory) := Stopped x m ∨ (Active d m ∧ m (x.s+3)=(left : ℤ))

theorem LiveData.current {x : ScanPacket} {d : Catalog x} {b credit m} (st : LiveData d b credit m) (fit : x.Fits) :
    Packet.Stored m x.areas.incumbent (wordsV b.val) := by
  have eqn : x.areas.template+([1]++wordsB x.a.B).length=x.areas.incumbent := by
    rw [List.length_append,List.length_singleton,fit.incumbent]; omega
  exact eqn ▸ (Packet.right (xs := [1]++wordsB x.a.B) (ys := wordsV b.val) st.prefix_)

theorem begins_decide {x : ScanPacket} {d : Catalog x} {b credit m} {first : ℕ} (hq : LiveData d b credit m) (fit : x.Fits)
    (began : GroupCount.Begins x.s x.a.n first x.left.length x.fee x.areas.incumbent (2*x.a.n) (d.stream.drop first) m) :
    Decision d credit m := by
  cases eqn : d.stream.drop first with
  | nil =>
    rw [eqn] at began
    obtain ⟨src,stride,tag,off⟩ := began
    exact Or.inl ⟨off,b,0,hq.wallet.base,hq.wallet.breakReg,hq.wallet.top,src,by rw [vector_length]; exact stride,tag,hq.current fit⟩
  | cons head tl =>
    rw [eqn] at began
    exact Or.inr ⟨⟨b,credit,hq,Or.inl ⟨first,head,tl,eqn,began⟩⟩,hq.wallet.balance⟩

theorem after_next {x : ScanPacket} {d : Catalog x} (g : View x) (report : Bool) {i k : ℕ} {m : Memory}
    {b : Candidate x.a.B} {credit : ℕ} (attached : Attached d g) (fit : x.Fits) (v : LiveData d b credit m) (heap : g.Heap m)
    (next : m (x.s+20)=g.stop) (success : m 25=0) (phase : m (x.s+4)=(if report then 2 else 1))
    (resume : report=true → i ≤ g.lefts.length ∧ k+1 ≤ g.maxRank ∧ m (x.s+24)=((g.first+i : ℕ):ℤ) ∧ m (x.s+25)=(g.position k : ℤ)) :
    ∃ u j, FuelPath terminalNext m u j ∧ j ≤ GroupView.seekFuel x.a.n x.total+36 ∧ Decision d credit u := by
  let xs := d.stream.drop g.stop
  have suffix := attached.remainder v next
  have rc : x.right.length ≤ x.total := Nat.le_add_left ..
  have tailBound : xs.length ≤ x.total := by dsimp [xs]; rw [List.length_drop,d.size]; omega
  obtain ⟨u,j,run,cost,out⟩ := GroupView.success_next g x.total report heap suffix v.wallet.base (Packet.head v.wallet.packet) attached.spill
    success (by simpa only [attached.spill] using phase) attached.left_bound rc tailBound (fun h => by
      simpa only [attached.spill] using resume h)
  refine ⟨u,j,run,cost,?_⟩
  rcases out with ⟨f,found⟩|⟨f,ready⟩
  · rw [attached.spill] at f
    have full := v.navigation fit (f.mono Finset.subset_union_left)
    have low := fit.low
    have old (i : ℕ) (lo : x.s ≤ i) (off : i ∉ GroupView.mutableSlots x.s) := f i (Finset.notMem_union.mpr ⟨fun hit => by
      have := Finset.mem_range.mp ((by decide : GroupView.navRegs ⊆ Finset.range 257) hit); omega,off⟩)
    have keep := heap.keep (u := u) (fun j lo _ off => by rw [attached.spill] at lo off; exact old _ lo off)
    have nxt := (old (x.s+20) (by omega) (by simp [GroupView.mutableSlots] <;> omega)).trans next
    exact Or.inr ⟨⟨b,credit,full,Or.inr ⟨g,attached,keep,nxt,found⟩⟩,full.wallet.balance⟩
  · rw [attached.spill] at f ready
    apply begins_decide (v.navigation fit f) fit (first := g.stop)
    simpa only [attached.stride] using ready

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
