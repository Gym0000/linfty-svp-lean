import LinftySVP.Layered.Impl.Terminal.PortGeometry

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Directory Search.Terminal

structure Catalog (x : ScanPacket) where
  keys : Fin x.total → Fin x.grid.gamma.p
  masks : Fin x.total → Fin (2^x.a.n)
  src : ℕ
  buffer : src=x.areas.records ∨ src=x.areas.sortTemp

def Catalog.stream {x : ScanPacket} (d : Catalog x) := Radix.rounds x.grid.gamma.p.size (compact d.keys)
theorem Catalog.size {x : ScanPacket} (d : Catalog x) : d.stream.length=x.total := (Radix.rounds_length ..).trans List.length_ofFn
def Catalog.fields {x : ScanPacket} (d : Catalog x) : List (ℕ × ℕ) :=
  [(7,x.areas.template),(8,x.fee),(9,2^x.a.n),(10,x.left.length),(12,x.leftBase),(13,x.rightBase),(14,d.src),
   (15,x.areas.masks),(16,x.areas.counts),(17,x.areas.offsets),(18,x.areas.ids),(19,x.areas.links),(30,x.total),(37,x.a.n)]

theorem Catalog.field_index {x : ScanPacket} (d : Catalog x) (e : ℕ × ℕ) (h : e ∈ d.fields) :
    e.1 < 40 ∧ 6 < e.1 ∧ (e.1 < 20 ∨ 27 < e.1) ∧ e.1≠31 := by
  have idx := List.mem_map_of_mem (f := Prod.fst) h
  simp [Catalog.fields] at idx
  omega

theorem Catalog.buffer_room {x : ScanPacket} (d : Catalog x) (fit : x.Fits) :
    x.areas.records ≤ d.src ∧ d.src+2*x.total ≤ x.areas.masks := by
  have a := fit.copy; have b := fit.masks
  rcases d.buffer with h|h <;> rw [h] <;> omega

structure Backing {x : ScanPacket} (d : Catalog x) (m : Memory) : Prop where
  slots : ∀ e ∈ d.fields, m (x.s+e.1)=(e.2 : ℤ)
  sorted : Sort.Pairs m d.src d.stream
  masks : ∀ i : Fin x.total, m (x.areas.masks+i.val)=((d.masks i).val : ℤ)

theorem Backing.keep {x : ScanPacket} {d : Catalog x} {m v : Memory} (h : Backing d m) (fit : x.Fits)
    (fixed : ∀ e ∈ d.fields, v (x.s+e.1)=m (x.s+e.1))
    (array : ∀ j, x.areas.records ≤ j → j < x.areas.counts → v j=m j) : Backing d v := by
  have hr := d.buffer_room fit
  have hi := fit.counts; have len := d.size
  exact ⟨fun e he => (fixed e he).trans (h.slots e he),h.sorted.keep (fun j lo cap => array j (by omega) (by omega)),
    fun i => (array _ (by omega) (by have := i.isLt; omega)).trans (h.masks i)⟩

structure LiveData {x : ScanPacket} (d : Catalog x) (best : Candidate x.a.B) (credit : ℕ) (m : Memory) : Prop where
  wallet : Wallet x.a x.w x.req x.areas.incumbent (2*x.a.n) credit m
  prefix_ : Packet.Stored m x.areas.template (Report.prefixWords x.a best)
  backing : Backing d m
  cap : credit ≤ Wcap x.a.n x.a.S

theorem prefix_end (x : ScanPacket) (best : Candidate x.a.B) (fit : x.Fits) :
    x.areas.template+(Report.prefixWords x.a best).length=x.areas.incumbent+2*x.a.n := by
  rw [Report.prefix_length,fit.incumbent,basis_length]; omega

theorem LiveData.keep {x : ScanPacket} {d : Catalog x} {b : Candidate x.a.B} {credit : ℕ} {m u : Memory}
    (h : LiveData d b credit m) (fit : x.Fits) (regs : ∀ j ≤ 2, u j=m j)
    (input : ∀ j, x.w.ptr ≤ j → j < x.s+4 → u j=m j) (fixed : ∀ e ∈ d.fields, u (x.s+e.1)=m (x.s+e.1))
    (work : ∀ j, x.areas.template ≤ j → j < x.areas.counts → u j=m j) : LiveData d b credit u := by
  have low := fit.pre; have end_ := prefix_end x b fit; have split := fit.split
  have copy := fit.copy; have masks := fit.masks; have counts := fit.counts; have inc := fit.incumbent
  have val (i : ℕ) (h : i ≤ 3) := input (x.s+i) (by omega) (by omega)
  have data := h.wallet
  refine ⟨⟨(regs 0 (by decide)).trans data.base,(regs 1 (by decide)).trans data.breakReg,(regs 2 (by decide)).trans data.top,?_,
    (by change u x.s=_; exact (val 0 (by decide)).trans data.child),(val 1 (by decide)).trans data.incumbent,
    (val 2 (by decide)).trans data.sizeReg,(val 3 (by decide)).trans data.balance⟩,?_,
    h.backing.keep fit fixed (fun j a b => work j (by omega) b),h.cap⟩
  · intro i hi
    have bound : x.w.ptr+i < x.s := by simp only [List.length_cons] at hi; unfold s Frame.spill; omega
    exact (input _ (by omega) (by omega)).trans (data.packet i hi)
  · intro i hi; exact (work _ (by omega) (by omega)).trans (h.prefix_ i hi)

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
