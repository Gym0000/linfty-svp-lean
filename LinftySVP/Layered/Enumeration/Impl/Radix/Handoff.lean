import LinftySVP.Layered.Enumeration.Impl.Radix.Journal

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Radix
open Algorithm Structured
open LinftySVP.Layered.Main (Input rootWindow cap packet)
open Main.Impl.Kit Main.Model
open Main.Impl.Terminal (vector_length)
open Main.Impl.Terminal.Packet (Stored)

def payload {n : ℕ} (vs : List (Vec n)) := vs.flatMap wordsV

theorem payload_eq {n : ℕ} (vs : List (Vec n)) :
    payload vs = Write.coordinateWords (Write.coordinates vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [payload,List.flatMap_cons,List.flatMap_append] at ih ⊢
    rw [ih]; congr 1; simp [wordsV,List.flatMap_def,List.map_ofFn,Function.comp_def]

@[simp] theorem payload_length {n : ℕ} (vs : List (Vec n)) :
    (payload vs).length = vs.length*(2*n) := by
  rw [payload_eq,Write.coordinateWords_length,Write.coordinates_length]; ring

theorem readVector_stored {n b : ℕ} {m : Memory} (v : Vec n)
    (h : Stored m b (wordsV v)) : readVector n b m = v := by
  have flat : (List.ofFn v).flatMap wordsQ = wordsV v := by
    simp [wordsV,List.flatMap_def,List.map_ofFn,Function.comp_def]
  funext i
  have pair := stored_chunk wordsQ (k := 2) (fun _ => rfl) (List.ofFn v) b i.val (by simp) (flat.symm ▸ h)
  have hn := pair 0 (by simp [wordsQ]); have hd := pair 1 (by simp [wordsQ])
  simp [wordsQ] at hn hd
  simp [readVector,Nat.mul_comm 2 i.val,hn,hd,Rat.num_div_den]

theorem vector_arena_read {p : Prices} {a : Input} {vs : List (Vec a.n)} {m : Memory}
    (h : Write.VectorArena (p.vectors a) a.n vs m) : readVectors p a m = vs := by
  unfold readVectors; simp only [h.count,Int.toNat_natCast]
  refine List.ext_getElem (by simp) fun i _ hright => by
    simp only [List.getElem_ofFn]
    have st : Stored m (p.vectors a+2) (payload vs) := (payload_eq vs).symm ▸ h.data
    exact readVector_stored _ (stored_chunk wordsV vector_length vs (p.vectors a+2) i hright st)

private theorem slice_domain (d : Finset ℕ) (f : ℕ → ℤ) : HasDomain (Heap.slice d f) d := fun i => by
  by_cases hi : i ∈ d <;> simp [Heap.slice,hi]

private theorem sep_domain {P Q : HProp} {D E : Finset ℕ}
    (p : ∀ h, P h → HasDomain h D) (q : ∀ h, Q h → HasDomain h E)
    {h : Heap} (hh : (P ∗ Q) h) : HasDomain h (D ∪ E) := by
  obtain ⟨l,r,hl,hr,_,eq⟩ := hh
  intro i; rw [Finset.mem_union,← p l hl i,← q r hr i,eq]
  cases x : l i <;> cases y : r i <;> simp [x,y]

theorem journal_domain {p : Prices} {a : Input} {j : Journal a.n} {h : Heap}
    (rep : journalRep p a j h) : HasDomain h (p.logCells a) := by
  let words := journalHeader j ++ j.rows.flatMap (recordWords a)
  let stop := p.logBase a+4+3*a.n*j.rows.length
  let unused := (p.slots a-j.rows.length)*(3*a.n)
  have len : words.length = 4+j.rows.length*(3*a.n) := by simp [words]
  have off : stop = p.logBase a+words.length := by rw [len]; unfold stop; ring
  have end_ : stop+unused = p.indexA a := by
    unfold stop unused Prices.indexA
    rw [Nat.mul_comm (3*a.n),Nat.add_assoc (p.logBase a+4)]
    have : j.rows.length * (3*a.n) + (p.slots a-j.rows.length)*(3*a.n) = p.slots a*(3*a.n) := by
      rw [← Nat.add_mul,Nat.add_sub_of_le rep.1]
    omega
  have split : cellRange (p.logBase a) words.length ∪ cellRange stop unused = p.logCells a := by
    ext i; simp only [cellRange,Prices.logCells,Finset.mem_union,Finset.mem_Ico]; omega
  rw [← split]
  exact sep_domain (fun _ h => by rw [show _ = _ from h]; exact slice_domain _ _)
    (by rintro _ ⟨v,rfl⟩; exact slice_domain _ _) (show (IsArray (p.logBase a) words ∗ Junk stop unused) h from rep.2.2.2.2)

theorem entry_domain {p : Prices} {a : Input} {j : Journal a.n} {h : Heap}
    (rep : entry p a j h) : HasDomain h (Finset.range (p.window a).hi) := by
  have cap := root_cap a; have lo : Main.cap a.n a.S ≤ p.logBase a := Nat.le_add_right ..
  have li := log_index p a; have ih := (p.handle_addresses_lt a).2.1
  have cover : (footprint (rootWindow a) ∪ p.logCells a) ∪ p.auxiliaryCells a = Finset.range (p.window a).hi := by
    ext i; simp only [footprint,rootWindow,Prices.auxiliaryCells,Prices.logCells,Finset.mem_union,
      Finset.mem_range,Finset.mem_Ico]; unfold rowsBase at li; omega
  rw [← cover]
  exact sep_domain (fun _ h => sep_domain (fun _ => packet_domain) (fun _ => journal_domain) h)
    (by rintro _ ⟨u,rfl⟩; exact slice_domain _ _) rep

theorem writer_owned {p : Prices} {a : Input} {vs : List (Vec a.n)}
    (fit : Write.Fits (p.window a) (p.vectors a) a.n vs) :
    Write.ownedCells (p.vectors a) vs ⊆ Finset.range (p.window a).hi := fun i h =>
  Finset.mem_range.mpr <| (Finset.mem_union.mp h).elim
    (fun h => (fit.placement.write_lt h).trans_le fit.placement.top)
    (fun h => (Finset.mem_Ico.mp h).2.trans_le fit.arenaEnd)

theorem writer_slice {p : Prices} {a : Input} {vs : List (Vec a.n)} {m : Memory}
    (fit : Write.Fits (p.window a) (p.vectors a) a.n vs)
    (room : (encodeVectorList vs).length ≤ p.outputRoom a)
    (base : m 0 = p.vectors a) (data : Write.VectorArena (p.vectors a) a.n vs m) :
    writerReady p a vs (Heap.slice (Write.ownedCells (p.vectors a) vs) m) := by
  refine ⟨fit,room,fun u agree => vector_arena_read ?_,⟨m,⟨base,data⟩,rfl⟩⟩
  have read (i : ℕ) (lo : p.vectors a ≤ i) (hi : i < p.vectors a+2+2*(vs.length*a.n)) : u i = m i :=
    agree _ _ (by
      have hd : i ∈ Write.ownedCells (p.vectors a) vs := Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨lo,hi⟩)
      simp only [Heap.slice,if_pos hd])
  exact ⟨(read _ le_rfl (by omega)).trans data.dimension, (read _ (by omega) (by omega)).trans data.count,
    fun i hi => by
      simp only [Write.coordinateWords_length,Write.coordinates_length] at hi
      exact (read _ (by omega) (by omega)).trans (data.data i (by simpa only [Write.coordinateWords_length,Write.coordinates_length] using hi))⟩

theorem writer_handoff {p : Prices} {a : Input} {j : Journal a.n} {m u : Memory} {F : HProp}
    (old : holds (entry p a j ∗ F) m)
    (fit : Write.Fits (p.window a) (p.vectors a) a.n (ordered a j.active))
    (room : (encodeVectorList (ordered a j.active)).length ≤ p.outputRoom a)
    (keep : SameOutside (Finset.range (p.window a).hi) m u)
    (base : u 0 = p.vectors a) (data : Write.VectorArena (p.vectors a) a.n (ordered a j.active) u) :
    holds (writerReady p a (ordered a j.active) ∗ F) u := by
  let D := Finset.range (p.window a).hi
  let B := Write.ownedCells (p.vectors a) (ordered a j.active)
  let Q := writerReady p a (ordered a j.active)
  have dis : Disjoint B (D \ B) := Finset.disjoint_sdiff
  have post : (Q ∗ reserve (D \ B)) (Heap.slice D u) := by
    have qw : Q (Heap.slice B u) := writer_slice fit room base data
    have joined : (Q ∗ reserve (D \ B)) (Heap.slice (B ∪ (D \ B)) u) := slice_sep dis qw ⟨u,rfl⟩
    rwa [Finset.union_sdiff_of_subset (writer_owned fit)] at joined
  have out := replaceSlice old (fun _ => entry_domain) keep post
  rw [sep_assoc, sep_comm (reserve (D \ B)) F,← sep_assoc] at out
  exact holds_left out

end LinftySVP.Layered.Enumeration.Impl.Radix
