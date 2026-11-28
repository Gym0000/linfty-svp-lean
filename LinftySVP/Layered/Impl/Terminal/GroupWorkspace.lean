import LinftySVP.Layered.Impl.Terminal.PortState
import LinftySVP.Layered.Impl.Terminal.PaidHeavy

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Heavy.Builder

private def buildBank := lightRegs ∪ histogramRegs ∪ scatterBank ∪ leafRegs ∪ layerHeadRegs ∪ Heavy.layerRegs

set_option maxRecDepth 6500 in
theorem outside_build {w : Window} {n N st : ℕ} {xs : List (Fin N)} {a : Stable.Arena w N (2^n) st xs.length}
    (p : Heavy.Builder.Page a) {i : ℕ} (addr : i ≤ 2 ∨ 257 < i) (before : i < p.counts) :
    i ∉ lightRegs ∪ buildWrites p := by
  have co : p.counts ≤ a.offsets := (Nat.le_add_right ..).trans p.countEnd
  have oi : a.offsets ≤ a.ids := (Nat.le_add_right ..).trans a.offsetEnd
  have il : a.ids ≤ p.links := (Nat.le_add_right ..).trans p.idSpace
  have cb : p.counts ≤ Heavy.countBase (arena p) 1 := Nat.le_add_right ..
  have lb : p.links ≤ Heavy.linkBase (arena p) 1 := Nat.le_add_right ..
  have nr : i ∉ buildBank := by
    rcases addr with hi|hi
    · interval_cases i <;> decide
    · exact fun h => by have := Finset.mem_range.mp ((by decide : buildBank ⊆ Finset.range 257) h); omega
  simp only [buildBank,Finset.mem_union,not_or] at nr
  simp only [buildWrites,histogramWrites,scatterArea,leafWrites,Heavy.layerWrites,Finset.mem_union,Finset.mem_Ico,not_or]
  obtain ⟨⟨⟨⟨⟨x,y⟩,z⟩,t⟩,f⟩,k⟩ := nr
  repeat' apply And.intro
  all_goals first | assumption | omega

theorem stage_mono (n : ℕ) {a b : ℕ} (ab : a ≤ b) : stageSteps n a ≤ stageSteps n b := by
  dsimp only [stageSteps]; omega

theorem group_live (s : Image) (own : Installed s) {x : ScanPacket} {d : Catalog x} {g : View x}
    {m : Memory} {b : Candidate x.a.B} {credit : ℕ} (fit : x.Fits) (data : LiveData d b credit m)
    (attached : Attached d g) (seeds : g.Inputs m) (active : m 3=1) (phase : m (x.s+4)=1) (next : m (x.s+20)=g.stop) :
    ∃ u k, Steps x.w (livePart s) m u k ∧ k ≤ stageSteps x.a.n x.right.length+27 ∧ LiveData d b credit u ∧ g.Heap u ∧
      u 25=0 ∧ u (x.s+4)=1 ∧ u (x.s+20)=g.stop := by
  let p := g.tables
  have low := fit.low; have high := x.w.above; have start := fit.head
  have cap := fit.spill_limit; have split := fit.split
  have end_ := prefix_end x b fit
  have frozenBuf := d.buffer_room fit
  have cell : p.spill=x.s := attached.spill
  have co : p.counts=x.areas.counts := attached.countBase
  have groupStart : g.storage.records=d.src := attached.records
  have frame (u : Memory) (f : SameOutside (lightRegs ∪ buildWrites p) m u)
      (post : g.light=false → Built p g.rightMask u) : LiveData d b credit u ∧ g.Heap u ∧ u (x.s+4)=1 ∧ u (x.s+20)=g.stop := by
    have eqn (j : ℕ) (range : j ≤ 2 ∨ 257 < j) (lt : j < x.areas.counts) := f j (outside_build p range (by rw [co]; exact lt))
    have before (j : ℕ) (hj : j < 44) : u (x.s+j)=m (x.s+j) := eqn _ (Or.inr (by omega)) (by omega)
    have after : LiveData d b credit u := data.keep fit (fun j hj => eqn j (Or.inl hj) (by omega))
      (fun j lo hi => eqn j (Or.inr (by omega)) (by omega))
      (fun e he => before _ (by have := d.field_index e he; omega)) (fun j lo hi => eqn j (Or.inr (by omega)) hi)
    have st := seeds.transport (u := u) (fun j hj _ => by rw [attached.spill]; exact before j hj)
      (fun j lo hi => by rw [groupStart] at lo; rw [attached.countBase] at hi; exact eqn j (Or.inr (by omega)) hi)
    exact ⟨after,st.finish post,(before 4 (by decide)).trans phase,(before 20 (by decide)).trans next⟩
  have size := g.rightUnique.length_le_card
  rw [Fintype.card_fin] at size
  have loc : p.spill=x.w.ptr+x.req.payload.length+1 := cell
  have sz := stage_mono x.a.n size
  cases mode : g.light with
  | true =>
    have selector : m (x.s+26)=1 := by simpa only [attached.spill,Seek.GroupView.bit,mode,if_true,Nat.cast_one] using seeds.style
    obtain ⟨u,run,f,ok,_⟩ := paid_light s own data.wallet.base (Packet.head data.wallet.packet) phase selector active
      (by change x.s+26 < x.w.hi; have := fit.parent; omega)
    obtain ⟨out,heap,ph,nxt⟩ := frame u (f.mono Finset.subset_union_left) (by intro h; simp [mode] at h)
    exact ⟨u,25,run,by omega,out,heap,ok,ph,nxt⟩
  | false =>
    have selector : m (p.spill+26)=0 := by simpa only [Seek.GroupView.bit,mode,Bool.false_eq_true,if_false,Nat.cast_zero] using seeds.style
    obtain ⟨u,k,run,price,f,ok,_,roots⟩ := paid_heavy s own p g.rightMask g.rightUnique g.dimension data.wallet.base
      (Packet.head data.wallet.packet) loc (cell.symm ▸ phase) selector active seeds.slots seeds.right
    obtain ⟨out,heap,ph,nxt⟩ := frame u f (fun _ => roots)
    exact ⟨u,k,run,by omega,out,heap,ok,ph,nxt⟩

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
