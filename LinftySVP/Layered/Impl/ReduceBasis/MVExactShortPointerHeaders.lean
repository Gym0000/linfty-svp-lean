import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortPointerLoose

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.PointerChart
open Algorithm Structured Kit ArrayKernel SlideMemory

structure FieldFact where
  slot : ℕ
  value : ℕ
  floor : Floor

def fieldRow (fs : List FieldFact) : Row :=
  (3,frame 0)::fs.map (fun f => (257+f.slot,⟨f.floor,.any,false⟩))

def fieldWords (fp : ℕ) (fs : List FieldFact) : List Slice := reg 3 fp::fs.map (fun f => field fp f.slot f.value)

theorem fieldRowHolds {fp : ℕ} {u : Memory} (hi : 257 < fp) (fs : List FieldFact)
    (fields : Known (fieldWords fp fs) u) (bounds : ∀ f∈fs, f.floor.Valid fp f.value) :
    Row.Holds fp (fieldRow fs) u := by
  intro k v hit _
  rcases List.mem_cons.mp hit with h|h
  · cases h
    simpa [loc,((scalar_holds ..).mp fields.1)] using valid_frame hi 0
  · obtain ⟨f,hf,eq⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := (Prod.mk.injEq ..).mp eq.symm
    have addr : loc fp (257+f.slot)=fp+f.slot := by unfold loc; split <;> omega
    rw [addr,(scalar_holds ..).mp (known_of_mem fields.2 (List.mem_map.mpr ⟨f,hf,rfl⟩))]
    exact ⟨bounds f hf,trivial,by simp⟩

theorem fieldRowOfReads {fp : ℕ} {u : Memory} {xs : List Slice} (hi : 257 < fp)
    (fs : List FieldFact) (known : Known xs u) (read : (Journal.entry xs).Reads (fieldWords fp fs))
    (bounds : ∀ f∈fs, f.floor.Valid fp f.value) : Row.Holds fp (fieldRow fs) u :=
  fieldRowHolds hi fs (known_of_subset read known) bounds

def candidate (t : Text) (s : Row) : Tree :=
  let a := inferBorrowed (fragment ctl (lowered t) 0) s
  PointerChart.pack a a.size.size 0 1

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank.PointerChart
