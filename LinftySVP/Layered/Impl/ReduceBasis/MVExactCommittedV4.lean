import LinftySVP.Layered.Impl.ReduceBasis.MVExactFlattenV4

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory

structure ClosedChunk extends Chunk where
  stop : ℕ

namespace ClosedChunk

def frontier (floor : ℕ) : List ClosedChunk → ℕ
  | [] => floor | c::_ => c.stop

def newest : List ClosedChunk → ℕ | [] => 0 | c::_ => c.node

/-- Newest first, as used when a new link updates the previously last node. -/
def Ordered (floor : ℕ) : List ClosedChunk → Prop
  | [] => True
  | c::cs => Ordered floor cs ∧ floor ≤ c.node ∧ frontier floor cs ≤ c.node ∧
      c.node+3 ≤ c.directory ∧ c.directory+5*c.queries.length ≤ c.stop

/-- The only field mutated by opening a later group is the newest next link.
Each descriptor and its payloads have their own protected interval. -/
def Stored (next : ℕ) : List ClosedChunk → Memory → Prop
  | [],_ => True
  | c::cs,u => Stored c.node cs u ∧ SlideMemory.Known (c.words next) u ∧
      DurableDir (c.node+3) c.stop c.directory c.queries u

def order (cs : List ClosedChunk) := (cs.map toChunk).reverse

theorem keep {floor next cs u v} (ord : Ordered floor cs) (h : Stored next cs u)
    (same : AgreeOn floor (frontier floor cs) v u) : Stored next cs v := by
  induction cs generalizing next with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨prev,lo,gap,low,high⟩ := ord
    change AgreeOn floor c.stop v u at same
    refine ⟨ih prev h.1 (fun i l r => same i l (by omega)),?_,
      DurableDir.keep h.2.2 (fun i l r => same i (by omega) r)⟩
    have heads := h.2.1
    simp only [Chunk.words,known_cons,known_nil,and_true,field,scalar_holds,Nat.add_zero] at heads ⊢
    obtain ⟨a,b,d⟩ := heads
    exact ⟨(same _ lo (by omega)).trans a,(same _ (by omega) (by omega)).trans b,
      (same _ (by omega) (by omega)).trans d⟩

theorem forward {floor cs tail limit u} (ord : Ordered floor cs) (h : Stored (firstNode tail) cs u)
    (bound : frontier floor cs ≤ limit) (after : Chain floor limit tail u) :
    Chain floor limit (order cs++tail) u := by
  induction cs generalizing tail with
  | nil => simpa [order] using after
  | cons c cs ih =>
    obtain ⟨prev,lo,gap,low,high⟩ := ord
    change c.stop ≤ limit at bound
    have group : DurableDir floor limit c.directory c.queries u := by
      intro v eq
      exact DirectoryBelow.enlarge (h.2.2 v (fun i l r => eq i (by omega) (r.trans_le bound))) bound
    have all := ih prev (tail := c.toChunk::tail) h.1 (gap.trans (by omega)) (⟨h.2.1,group,after⟩)
    simpa [order,List.append_assoc] using all

theorem rooms {floor cs limit} (ord : Ordered floor cs) (bound : frontier floor cs ≤ limit) :
    ∀ x∈order cs, ChunkRoom floor limit x := by
  induction cs with
  | nil => simp [order]
  | cons c cs ih =>
    obtain ⟨prev,lo,gap,low,high⟩ := ord
    change c.stop ≤ limit at bound
    intro x hx
    have mem : x∈order cs ∨ x=c.toChunk := by simpa [order] using hx
    rcases mem with inside|rfl
    · exact ih prev (gap.trans (by omega)) _ inside
    · exact ⟨lo,by omega,by omega,high.trans bound⟩

theorem as_chain {floor cs limit u} (ord : Ordered floor cs) (h : Stored 0 cs u)
    (bound : frontier floor cs ≤ limit) : Chain floor limit (order cs) u := by
  simpa using forward (tail := []) ord h bound trivial

end ClosedChunk

/-- Canonical packed child output supplies the persistence premise needed for
a subsequent parent-frame update and group flatten. -/
theorem durable_of_packed {u rp zp floor limit} (qs : List Query)
    (has : SlideDurable.Packed u qs rp zp) (floorHi : 257 < floor)
    (rs : floor ≤ rp) (zs : floor ≤ zp) (re : rp+5*qs.length ≤ limit)
    (ze : zp+SlidePort.wordsUsed qs ≤ limit) : DurableDir floor limit rp qs u := by
  intro v eq
  have fr : SameOutside ((u.support ∪ v.support) \ Finset.Ico floor limit) u v := by
    intro i outside
    by_cases band : i∈Finset.Ico floor limit
    · exact eq i (Finset.mem_Ico.mp band).1 (Finset.mem_Ico.mp band).2
    · have miss : i∉u.support ∪ v.support := fun h => outside (Finset.mem_sdiff.mpr ⟨h,band⟩)
      obtain ⟨a,b⟩ := Finset.notMem_union.mp miss
      rw [Finsupp.notMem_support_iff.mp a,Finsupp.notMem_support_iff.mp b]
  have lift := SlideDurable.keep fr (r := rp) (z := zp) (qs := qs) (by
    intro i hit into
    have no := (Finset.mem_sdiff.mp into).2
    simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico] at hit no
    omega) has
  exact packed_directory qs lift (by omega) (by omega) re ze

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
