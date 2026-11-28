import LinftySVP.Layered.Impl.Merge.Control
import LinftySVP.Layered.Impl.Merge.Work

/-! The first successful work guard runs the actual table builder once. Its
count layers, stable starts and occurrence IDs stay below the child backlink. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.SetupTable
open Algorithm Structured Kit Model
open Machine (Reg)
open private Layers.bankCells from LinftySVP.Layered.Impl.Merge.Layers

def writes (A : Instance) := Bucket.touched (A.base+A.n*A.C) (A.C+A.C+A.ys.length) ∪ Layers.tableWrites A.base A.n A.C

private theorem inside (A : Instance) (j : ℕ) (h : j ∈ writes A) :
    j ∈ Finset.Icc 100 256 ∨ A.base ≤ j ∧ j < A.output := by
  have off : A.offsets = A.base+(A.n+1)*A.C := rfl
  have pool : A.ids = A.offsets+A.C := rfl
  have endAt : A.output = A.ids+A.ys.length := rfl
  rw [Nat.succ_mul] at off
  simp only [writes,Bucket.touched,Bucket.regs,Key.keyWrites,Key.writes,Layers.tableWrites,Layers.bankCells,
    cellRange,Finset.mem_union,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,show ctl=256 from rfl] at h ⊢
  omega

theorem frame {A : Instance} {m z : Memory} (f : SameOutside (writes A) m z) {j}
    (reg : j < 100 ∨ 256 < j) (heap : j < A.base ∨ A.output ≤ j) : z j = m j := by
  apply f; intro mem; have choices := inside A _ mem
  simp only [Finset.mem_Icc] at choices; omega

theorem footprint_fit (A : Instance) (sz : A.size) (fit : A.ys.length ≤ Lcap A.n) : writes A ⊆ footprint A.w := by
  have base : A.w.ptr ≤ A.base := by dsimp [Instance.base,Instance.b,Frame.start]; omega
  have cap := A.addresses 0 fit (Nat.zero_le _)
  have child := (A.child_fit sz).2.2
  intro j hj; rcases inside A j hj with reg|heap
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by obtain ⟨_,h⟩ := Finset.mem_Icc.mp reg; omega))
  · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨base.trans heap.1,by simp only [Nat.mul_zero,Nat.add_zero] at cap; omega⟩)

theorem build (A : Instance) {red} (call : A.callable red) (sz : A.size) (m : Memory) (live : Bank.Live A m) :
    ∃ z k, Steps A.w (.seq Machine.buildBuckets Machine.buildLayers) m z k ∧
      k ≤ 15*A.C+(52*A.n+33)*A.ys.length+24+(A.n*(15*A.C+12)+6) ∧ SameOutside (writes A) m z ∧
      Bank.Live A z ∧ A.table z := by
  have pin := live.pins
  have loc : Addresses.Output m A.n A.b A.ys.length (page A.n A.a.S) := by
    refine ⟨pin 59 (by decide),pin 60 (by decide),pin 61 (by decide),pin 62 (by decide),?_⟩
    have got : m 64 = (A.child.ptr:ℤ) := pin 64 (by decide)
    simpa only [Instance.child,childWindow,Window.atOffset,Nat.one_mul,Instance.b,Instance.req,Frame.start] using got
  have keys : Key.Constants m A.R := ⟨pin 12 (by decide),pin 13 (by decide),pin 14 (by decide),pin 15 (by decide),
    pin 53 (by decide),pin 54 (by decide)⟩
  obtain ⟨z,k,run,bnd,f,out⟩ := IndexFromPacket.build m call.1 call.2 sz live.packet keys
    (pin 40 (by decide)) (pin 41 (by decide)) (pin 42 (by decide)) (pin 57 (by decide)) (pin 58 (by decide)) loc
  have keep : SameOutside (writes A) m z := f
  have hi := A.w.above
  have split : A.base = A.w.ptr+A.req.payload.length+1+31 := rfl
  have small {i : ℕ} (h : i < 100) : z i = m i := frame keep (.inl h) (.inl (by omega))
  have raw {i : ℕ} (lo : 256 < i) (before : i < A.base) : z i = m i := frame keep (.inr lo) (.inl before)
  have old := live.packet
  have header : PacketData A.w A.req.payload z := ⟨(small (by decide)).trans old.base,(small (by decide)).trans old.brkReg,
    (small (by decide)).trans old.top,(raw (by decide) (by omega)).trans old.brk,old.room,(raw (by omega) (by omega)).trans old.head,
    fun i lt => (raw (by omega) (by omega)).trans (old.word i lt)⟩
  have pinned : Bank.Pins A z := fun i mem => (small (Finset.mem_range.mp ((by decide : Bank.slots ⊆ Finset.range 100) mem))).trans (pin i mem)
  have widths : Bank.Widths A.w z := by
    intro i mem; have h := Finset.mem_range.mp ((by decide : (Machine.savedRegs.map Fin.val).toFinset ⊆ Finset.range 100)
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,mem,rfl⟩)))
    rw [small h]; exact live.widths i mem
  have radius : A.R.value = rationalWidth A.n A.d.ell (A.level+1) := WireFacts.radius_value A.a A.d.ell (WireFacts.scale call.1).1.le _
  refine ⟨_,_,run,bnd,keep,⟨header,pinned,widths⟩,?_⟩
  change Lookup.Stored A.arena z (Search.InternalWork.occurrenceTable A.Y (ternary A.R.value)) A.base 0
  rw [radius]; exact out

end LinftySVP.Layered.Main.Impl.Merge.SetupTable
