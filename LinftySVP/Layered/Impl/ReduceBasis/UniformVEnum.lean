import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumFrom
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumCVP
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedChild
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumBody

/-! Uniform physical entry for the complete Voronoi enumeration called by
the representative-layer program. The same returned table is packed in
slot order and the two returned ledger words belong to that execution. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
set_option maxRecDepth 12000

theorem enumerateU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp ops pk : ℕ)
    (lay : Walk.Arrangement B V p s tp vp zp (zp+d)) :
    let r := C5.enumerate B V t
    let out := Enum.valuesBase zp m d (2^d)
    Fragment Enum.body (Enum.bodyWrites zp m d)
      (fun a => Face.Input B t V p s tp vp a ∧ a arena.val=(zp : ℤ) ∧ MV.Ledger a ops pk)
      (fun u => u Enum.output.val=(out : ℤ) ∧ u Enum.length.val=(r.out.length : ℤ) ∧
        Packed u out r.out ∧ MV.Ledger u (ops+r.localOps) (max pk r.peak)) := by
  intro r out
  apply Path.fragment (fun _ h => Enum.body_path h.1 lay h.2.1 ops pk h.2.2)
  intro a h
  let dp := zp+d+2*m
  let tb := Enum.firstSlot zp m d
  let n := 2^d
  obtain ⟨b,entry,ab,v⟩ := Path.run (addressesU B t V p s tp vp zp lay) a (fun j => ⟨(h j).1,(h j).2.1⟩)
  obtain ⟨c,cvp,bc,answer⟩ := Path.run (cvpU B t V p s tp vp zp (zp+d) ops pk lay) b
    (fun j => ⟨(v j).1.input,(v j).1.currentPtr,(v j).2.1,(h j).2.2.keep (ab j) (by decide) (by decide)⟩)
  have reg j (q : R) (free : q.val∉CVP.regs) := bc j q.val (by
    have hi := lay.above
    have := q.isLt
    simp [CVP.writes,words,free]; omega)
  have hc j : Enum.Frame B t V p s tp vp zp dp tb n (c j) :=
    ⟨(answer j).2.2,(v j).1.layout,(v j).1.ordered,(reg j current (by decide)).trans (v j).1.currentPtr,
     (reg j trial (by decide)).trans (v j).1.trialPtr,(reg j table (by decide)).trans (v j).1.tablePtr,
     (reg j slots (by decide)).trans (v j).1.cap⟩
  let C := C5.cvp B V t
  obtain ⟨u,fromSeed,_,_⟩ := Path.run (enumerateFromU B t V p s tp vp zp dp tb out C.out (ops+C.localOps)
    (max pk C.peak) (by dsimp [out,Enum.valuesBase,tb]; omega)) c
    (fun j => ⟨hc j,(answer j).1,(reg j Enum.output (by decide)).trans (v j).2.2,(answer j).2.1⟩)
  exact ⟨_,entry.seq (cvp.seq (fromSeed.seq (Path.skip _)))⟩

/-- The enumeration premise used by the published child adapter. -/
theorem enumUniform : UniformPreparedChild.EnumUniform := by
  intro m d B t V p s tp vp zp ops pk layout
  exact ⟨_,(enumerateU B t V p s tp vp zp ops pk layout).weaken (fun _ => id) (fun _ _ => trivial)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
