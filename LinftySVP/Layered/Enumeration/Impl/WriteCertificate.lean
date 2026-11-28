import LinftySVP.Layered.Enumeration.Impl.Write

/-! Framed adapter for the writer's temporary, fixed-input protocol.
It uses the same actual returning execution as the physical contract. -/

noncomputable section

namespace LinftySVP.Layered.Enumeration.Write

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit

/-- The writer owns the output, scratch, and its read-only input arena. -/
def ownedCells {n : ℕ} (p : ℕ) (vs : List (Vec n)) : Finset ℕ :=
  writeCells p (encodeVectorList vs).length ∪ Finset.Ico p (p+2+2*(vs.length*n))

private def onCells (D : Finset ℕ) (P : Memory → Prop) : HProp :=
  fun h => ∃ m, P m ∧ h = Heap.slice D m

private theorem onCells_domain {D : Finset ℕ} {P : Memory → Prop} {h : Heap}
    (hyp : onCells D P h) : HasDomain h D := by
  obtain ⟨m,_,rfl⟩ := hyp
  intro i
  by_cases hi : i ∈ D <;> simp [Heap.slice,hi]

private theorem onCells_read {D : Finset ℕ} {P : Memory → Prop} {m : Memory}
    (hyp : holds (onCells D P) m) : ∃ u, P u ∧ ∀ i ∈ D, m i = u i := by
  obtain ⟨d,u,hu,eq⟩ := hyp
  refine ⟨u,hu,fun i hi => ?_⟩
  have atI := congrFun eq i
  by_cases hd : i ∈ d
  · simpa [Heap.slice,hd,hi] using atI
  · simp [Heap.slice,hd,hi] at atI

/-- A caller can pick the instance by the represented input and use any
disjoint frame. The public decoded value is the same represented list. -/
def port {n : ℕ} (p : ℕ) (vs : List (Vec n)) : Protocol where
  In := Unit
  Out := Option (List (Vec n))
  pre := fun _ => onCells (ownedCells p vs) fun m => m 0 = p ∧ VectorArena p n vs m
  post := fun y => onCells (ownedCells p vs) fun m =>
    VectorArena p n vs m ∧ PublicBuffer (encodeVectorList vs) m ∧ y = some vs
  decode := decodeAllOutput n
  model := fun _ => Model.costed (25*(encodeVectorList vs).length+88) (some vs)

private theorem entry_read {p n : ℕ} {vs : List (Vec n)} {m : Memory}
    (h : holds ((port p vs).pre ()) m) : m 0 = p ∧ VectorArena p n vs m := by
  obtain ⟨u,⟨base,arena⟩,agree⟩ := onCells_read h
  have frame (i : ℕ) (lo : p ≤ i) (hi : i < p+2+2*(vs.length*n)) : m i = u i :=
    agree i (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨lo,hi⟩))
  refine ⟨(agree 0 (by simp [ownedCells,writeCells])).trans base,
    ⟨(frame p le_rfl (by omega)).trans arena.dimension,
      (frame (p+1) (by omega) (by omega)).trans arena.count,?_⟩⟩
  intro i hi
  have size : i < 2*(vs.length*n) := by simpa only [coordinateWords_length,coordinates_length] using hi
  exact (frame (p+2+i) (by omega) (by omega)).trans (arena.data i hi)

theorem port_decode {p n : ℕ} {vs : List (Vec n)} (y : (port p vs).Out) (m : Memory)
    (h : holds ((port p vs).post y) m) : (port p vs).decode m = y := by
  obtain ⟨u,⟨_,buf,hy⟩,agree⟩ := onCells_read h
  have read (a : ℕ) (ha : a < (encodeVectorList vs).length+1) : m a = u a :=
    agree a (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr ha)))
  have out : PublicBuffer (encodeVectorList vs) m :=
    ⟨(read 0 (by omega)).trans buf.header,fun i hi => (read _ (by omega)).trans (buf.cells i hi)⟩
  exact out.decode.trans hy.symm

def realization {w : Window} {p n : ℕ} {vs : List (Vec n)} (fit : Fits w p n vs) :
    Realization text (port p vs) w (fun _ => some vs) (fun _ => 25*(encodeVectorList vs).length+88) where
  ceiling := 25*(encodeVectorList vs).length+88
  paths m entry := by
    obtain ⟨⟨⟩,h⟩ := entry
    obtain ⟨base,arena⟩ := entry_read h
    obtain ⟨u,k,run,paid,frame,stored,buffer,_⟩ := text_run fit base arena
    refine ⟨u,k,run,paid,?_⟩
    rintro ⟨⟩ F hs
    exact ⟨replaceSlice hs (fun _ hp => onCells_domain hp) (frame.mono Finset.subset_union_left)
      ⟨u,⟨stored,buffer,rfl⟩,rfl⟩,paid⟩

end LinftySVP.Layered.Enumeration.Write
