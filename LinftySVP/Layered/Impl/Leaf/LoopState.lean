import LinftySVP.Layered.Impl.Leaf.StartFull
import LinftySVP.Layered.Impl.AdaptersReadback

/-! The loop's live packet, inverse and ordered occurrence list, with an
address-wise preservation rule for each actual phase. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.LoopState

open Algorithm Structured Model Kit Workspace GeometryLayout ReduceBasis

set_option maxRecDepth 12000
open private wordsV_length from LinftySVP.Layered.Main.Interface
open private Adapters.stored_chunk from LinftySVP.Layered.Impl.AdaptersReadback

variable {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}

def words {n : ℕ} (xs : List (Vec n)) := xs.flatMap wordsV

theorem words_count {n : ℕ} (xs : List (Vec n)) : (words xs).length = 2*n*xs.length := by
  have q := listWords_length xs
  change (words xs).length+1 = _ at q
  omega

structure Live (x : View a w d c) (left : ℕ) (xs : List (Vec a.n)) (m : Memory) : Prop where
  ready : StartFull.Ready x m
  counter : m 4 = left
  count : m 9 = xs.length
  cap : xs.length ≤ Lcap a.n
  stored : Copy.Stored m x.retained (words xs)

def abi : Finset ℕ := Control.bankABI ∪ SamplerCache.cells ∪ {4,9,207,208,209}
def liveRegs : Finset ℕ := abi ∪ paramsCells
def packetCells (x : View a w d c) := Finset.Ico w.ptr x.spill
def inverseCells (x : View a w d c) := VectorScan.cells x.geom.inverse (a.n*a.n)
def keptCells (x : View a w d c) (len : ℕ) :=
  (packetCells x ∪ inverseCells x) ∪ Finset.Ico x.retained (x.dest len)

theorem keep {x : View a w d c} {left : ℕ} {xs : List (Vec a.n)} {m u : Memory}
    (h : Live x left xs m)
    (regs : ∀ i ∈ abi, u i = m i)
    (data : ∀ i ∈ keptCells x xs.length, u i = m i)
    (geometry : Params x.geom u) : Live x left xs u := by
  have packet := Control.keep_packet h.ready.packet
    (fun i hi => regs i (Finset.mem_union_left _ (Finset.mem_union_left _ hi)))
    (fun i lo hi => data i (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨lo,hi⟩))))
  have table (i j : Fin a.n) : Rational.Pair u ((matrixRow x.geom.inverse i).atIndex j.val)
      (rationalInverse d.gamma.basis i j) := by
    obtain ⟨lo,hi⟩ := row_cell (p := x.geom.inverse) i j
    exact ⟨(data _ (Finset.mem_union_left _ (Finset.mem_union_right _ lo))).trans (h.ready.inverse i j).num,
      (data _ (Finset.mem_union_left _ (Finset.mem_union_right _ hi))).trans (h.ready.inverse i j).den⟩
  refine ⟨⟨packet,geometry,table,h.ready.cache.keep (fun i hi => regs i
      (Finset.mem_union_left _ (Finset.mem_union_right _ hi))),
      (regs 207 (by decide)).trans h.ready.child,(regs 208 (by decide)).trans h.ready.cap,
      (regs 209 (by decide)).trans h.ready.retained⟩,
    (regs 4 (by decide)).trans h.counter,(regs 9 (by decide)).trans h.count,h.cap,?_⟩
  intro i hi
  have bound : x.retained+i < x.dest xs.length := by
    unfold View.dest
    rw [← words_count xs]
    omega
  exact (data _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,bound⟩))).trans (h.stored i hi)

theorem keep_regs {x : View a w d c} {left : ℕ} {xs : List (Vec a.n)} {m u : Memory} {F : Finset ℕ}
    (h : Live x left xs m) (frame : SameOutside F m u) (apart : Disjoint liveRegs F)
    (bank : F ⊆ Finset.range 258) : Live x left xs u := by
  have h0 : ∀ i ∈ keptCells x xs.length, 257 < i := by
    intro i hi
    have lo := w.above
    have r := x.retained_low
    have a := x.geom.basisLow
    have c := x.geom.basisEnd
    have d := x.geom.centerEnd
    have e := x.geom.proposalEnd
    simp [keptCells,packetCells,inverseCells,VectorScan.cells,Finset.mem_Ico] at hi
    omega
  have disj : Disjoint paramsCells F :=
    Finset.disjoint_left.mpr (fun i hi he => Finset.disjoint_left.mp apart (Finset.mem_union_right _ hi) he)
  exact keep h (fun i hi => frame i (fun e => Finset.disjoint_left.mp apart (Finset.mem_union_left _ hi) e))
    (fun i hi => frame i (fun he => by have := Finset.mem_range.mp (bank he); have := h0 i hi; omega))
    (h.ready.geometry.keep frame disj)

theorem geometry_safe (x : View a w d c) (len : ℕ) :
    Disjoint (keptCells x len) (ProposalGeometry.writes x.geom) := by
  have low := w.above
  have sp := x.proposal_def
  have ip := x.geom.proposalEnd
  have ie := x.geom.inverseEnd
  have cp := x.geom.centerEnd
  have cb := x.geom.basisEnd
  have cl := x.geom.basisLow
  have rt : x.retained = x.geom.coeff+2*a.n := rfl
  apply Finset.disjoint_left.mpr
  intro i h h'
  simp [keptCells,packetCells,inverseCells,VectorScan.cells,Finset.mem_Ico] at h
  have cube : Cube.writes ⊆ Finset.range 258 := by decide
  have ck : ProposalGeometry.checkWrites ⊆ Finset.range 258 := by decide
  simp only [ProposalGeometry.writes,VectorScan.writes,Finset.mem_union] at h'
  rcases h' with ((s|s)|(s|s))|(s|s)
  · have := VectorScan.scratch_bank s; omega
  · have := Finset.mem_Ico.mp s; omega
  · have := VectorScan.scratch_bank s; omega
  · have := Finset.mem_Ico.mp s; omega
  · have := Finset.mem_range.mp (ck s); omega
  · have := Finset.mem_range.mp (cube s); omega

theorem after_geometry {x : View a w d c} {left : ℕ} {xs : List (Vec a.n)} {m u : Memory}
    (h : Live x left xs m) (frame : SameOutside (ProposalGeometry.writes x.geom) m u)
    (geometry : Params x.geom u) : Live x left xs u := by
  have regs : ∀ i ∈ abi, u i = m i := by
    intro i hi
    apply frame
    have h₀ := Finset.mem_range.mp ((by decide : abi ⊆ Finset.range 258) hi)
    have low := x.geom.basisLow
    have m := x.geom.basisEnd
    have n := x.geom.centerEnd
    have o := x.geom.proposalEnd
    have p := x.geom.inverseEnd
    intro conflict
    simp only [ProposalGeometry.writes,VectorScan.writes,Finset.mem_union] at conflict
    rcases conflict with ((s|s)|(s|s))|(s|s)
    · exact Finset.disjoint_left.mp (by decide) hi s
    · have := Finset.mem_Ico.mp s; omega
    · exact Finset.disjoint_left.mp (by decide) hi s
    · have := Finset.mem_Ico.mp s; omega
    · exact Finset.disjoint_left.mp (by decide) hi s
    · exact Finset.disjoint_left.mp (by decide) hi s
  exact keep h regs (fun i hi => frame i (fun he => Finset.disjoint_left.mp (geometry_safe x xs.length) hi he)) geometry

theorem source {x : View a w d c} {m : Memory} (data : PacketData w x.req.payload m) :
    (VectorScan.vec x.geom.center).stores m c ∧
    ∀ i : Fin a.n, (matrixRow x.geom.basis i).stores m (d.gamma.basis i) := by
  have fields := Wire.fields data
  have rows : Prime.Prepare.pairs (entries d.gamma.basis) =
      (List.ofFn (fun i : Fin a.n => wordsV (d.gamma.basis i))).flatten := by
    simp [Prime.Prepare.pairs,entries,List.flatMap_def,List.map_flatten,List.flatten_flatten,List.map_ofFn,
      wordsV,Function.comp_def]
  refine ⟨VectorScan.stores_of_words fields.node,?_⟩
  intro i
  have data' : Copy.Stored m x.geom.basis
      (List.ofFn (fun j : Fin a.n => wordsV (d.gamma.basis j))).flatten := by
    rw [← rows]
    exact fields.basis
  have row := (Adapters.stored_chunk (fun j : Fin a.n => wordsV (d.gamma.basis j))
    (fun _ => wordsV_length _) data') i
  change (VectorScan.vec (x.geom.basis+2*(i.val*a.n))).stores m (d.gamma.basis i)
  apply VectorScan.stores_of_words
  rw [show x.geom.basis+2*(i.val*a.n) = x.geom.basis+i.val*(2*a.n) by ring]
  exact row

end LinftySVP.Layered.Main.Impl.Leaf.LoopState
