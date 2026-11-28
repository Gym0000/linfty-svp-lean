import LinftySVP.Layered.Impl.ReduceBasis.MVEnumFrom

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def bodyRegs : Finset ℕ := prepRegs ∪ CVP.regs ∪ fromRegs
def past (zp m d : ℕ) := valuesBase zp m d (2^d)+(2^d)*d
def bodyWrites (zp m d : ℕ) := bodyRegs ∪ Finset.Ico zp (past zp m d)

theorem cvp_sub (zp m d : ℕ) : CVP.writes m d zp (zp+d)⊆bodyWrites zp m d := by
  apply Finset.union_subset_union (by decide : CVP.regs⊆bodyRegs)
  intro i hi; simp [words,past,valuesBase,firstSlot] at hi ⊢; omega

theorem from_sub (zp m d : ℕ) : fromWrites d (2^d) zp (zp+d+2*m) (firstSlot zp m d) (valuesBase zp m d (2^d))⊆bodyWrites zp m d := by
  apply Finset.union_subset_union (by decide : fromRegs⊆bodyRegs)
  intro i hi
  simp [coreWords,auxWords,words,tableWords,past,valuesBase,firstSlot] at hi ⊢; omega

theorem model {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) :
    let cv := C5.cvp B V t
    let after := C5.enumerateFrom B V t cv.out
    C5.enumerate B V t=⟨after.out,cv.localOps+after.localOps,after.calls,max cv.peak after.peak⟩ := by
  simp [C5.enumerate,Bind.bind,CVP.calls_nil]

theorem body_path {m d B t V p s tp vp zp a} (price : @Face.Input m d B t V p s tp vp a)
    (layout : Walk.Arrangement B V p s tp vp zp (zp+d)) (arenaIn : a arena.val=(zp : ℤ)) (ops pk : ℕ)
    (cash : Ledger a ops pk) :
    let r := C5.enumerate B V t
    let dst := valuesBase zp m d (2^d)
    ∃ u, Physical body a u ∧ SameOutside (bodyWrites zp m d) a u ∧ u output.val=(dst : ℤ) ∧
      u length.val=(r.out.length : ℤ) ∧ Packed u dst r.out ∧ Ledger u (ops+r.localOps) (max pk r.peak) := by
  intro r dst
  let dp := zp+d+2*m
  let tb := firstSlot zp m d
  let n := 2^d
  obtain ⟨b,enter,ab,h,xp,optr⟩ := addresses_path price layout arenaIn
  obtain ⟨c,cv,bc,z,paid,prices⟩ := CVP.body_path h.input layout h.currentPtr xp ops pk (cash.keep ab (by decide) (by decide))
  have reg (q : R) (free : q.val∉CVP.regs) := bc q.val (by
    have high := layout.above; have := q.isLt; simp [CVP.writes,words,free]; omega)
  have hc : Frame B t V p s tp vp zp dp tb n c := ⟨prices,h.layout,h.ordered,(reg current (by decide)).trans h.currentPtr,
    (reg trial (by decide)).trans h.trialPtr,(reg table (by decide)).trans h.tablePtr,(reg slots (by decide)).trans h.cap⟩
  obtain ⟨u,run,cu,o,len,vals,sub⟩ := from_path hc (C5.cvp B V t).out z _ _ paid dst ((reg output (by decide)).trans optr)
    (by dsimp [dst,valuesBase,tb,n]; omega)
  have fr := ((ab.mono ((show prepRegs⊆bodyRegs by decide).trans Finset.subset_union_left)).trans (bc.mono (cvp_sub zp m d))).trans
    (cu.mono (from_sub zp m d))
  refine ⟨_,enter.seq (cv.seq (run.seq (Physical.skip _))),fr,o,?_,?_,?_⟩
  · simpa only [r,model] using len
  · simpa only [r,model] using vals
  · simpa only [r,model,Nat.add_assoc,max_assoc] using sub

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
