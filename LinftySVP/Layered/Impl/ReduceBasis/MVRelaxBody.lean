import LinftySVP.Layered.Impl.ReduceBasis.MVRelaxCommit

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def changes {m d} (B : Mat m d) (t : Point m) (lo : ℚ) (A : Table d) (z : Coeff d) (dst tb : ℕ) :=
  scratch dst d ∪ commitWrites B t lo A z tb

/-- The body witnesses its four stages and the inputs used by their
cost lemmas, with the frame and final ledger from the same execution. -/
theorem body_stages {m d B t x y bound A p s tp xp yp dp tb a}
    (h : @Input m d B t x y bound A p s tp xp yp dp tb a) (ops pk : ℕ) (ledger : Ledger a ops pk) :
    let z := x+y
    let r := C5.relax B t x bound A y
    ∃ b c e u, Physical (seqs trialParts) a b ∧ Physical (seqs decisionParts) b c ∧
      Physical (seqs billParts) c e ∧ Physical commitCode e u ∧
      (Input B t x y bound A p s tp xp yp dp tb b ∧ b key.val=(C5.parity z : ℤ) ∧
        Rational.Pair b q.val (C5.score B t z)) ∧
      Input B t x y bound A p s tp xp yp dp tb c ∧
      (Input B t x y bound A p s tp xp yp dp tb e ∧ CoeffAt e dp z ∧
        Decision B t (C5.score B t z) A tb (C5.parity z) e ∧ Rational.Pair e q.val (C5.score B t z)) ∧
      SameOutside (changes B t bound A z dp tb) a u ∧ Slots.At r.out tb u ∧
      Ledger u (ops+r.localOps) (max pk r.peak) := by
  intro z r
  let j := C5.parity z
  let v := C5.score B t z
  obtain ⟨b,trial,ab,vec,index,qval⟩ := trial_path h
  have ab' := ab.mono (Finset.union_subset_union (by decide : trialRegisters⊆registers) (by rfl))
  have hb := h.keep ab'
  have cashB := ledger.keep ab
    (by have := h.placement.above; simp [trialArea,trialRegisters,locals,words,MV.ledger,show ctl=256 from rfl]; omega)
    (by have := h.placement.above; simp [trialArea,trialRegisters,locals,words,peak,show ctl=256 from rfl]; omega)
  obtain ⟨c,inspect,bc,dec⟩ := decision_path hb.prices tb A j v hb.cells hb.tablePtr hb.capacity index qval
  have addReg {X : Finset ℕ} (hx : X⊆registers) : X⊆scratch dp d := hx.trans Finset.subset_union_left
  have ac := ab'.trans (bc.mono (addReg (by decide)))
  have hc := h.keep ac
  have cashC := cashB.keep bc (by decide) (by decide)
  obtain ⟨e,charge,ce,billed⟩ := bill_path hc ops pk cashC dec.cost
  have ae := ac.trans (ce.mono (addReg (by decide)))
  have he := h.keep ae
  have current := dec.keep ce (by decide) (by decide) (by decide)
  have ve := vec.keep (by decide : 256≤257) ((bc.mono (by decide : inspectWrites⊆locals 256)).trans (ce.mono (by decide)))
  have q' := keepPair ce (by decide) (by decide) (keepPair bc (by decide) (by decide) qval)
  obtain ⟨u,write,eu,ret⟩ := commit_path he z ve current q'
  have budgetReg (reg : R) (out : reg.val∉insert 190 vecTemps) : reg.val∉commitWrites B t bound A z tb := by
    intro hit
    rcases Finset.mem_union.mp hit with old|hw
    · exact out old
    · by_cases ok : accept B t bound A z=true
      · have low : tb≤Slots.atIndex tb d (C5.parity z) := Nat.le_add_right ..
        have hi := h.cells.above
        have small := reg.isLt
        simp only [ok,ite_true,words,Finset.mem_Ico] at hw
        omega
      · simpa [ok] using hw
  have cash := billed.keep eu (budgetReg MV.ledger (by decide)) (budgetReg peak (by decide))
  refine ⟨b,c,e,u,trial,inspect,charge,write,⟨hb,index,qval⟩,hc,⟨he,ve,current,q'⟩,
    (ae.mono Finset.subset_union_left).trans (eu.mono Finset.subset_union_right),?_,?_⟩
  · simpa only [r,model_eq,C5.arithmetic,z] using ret
  · simpa only [r,model_eq,C5.arithmetic] using cash

theorem body_path {m d B t x y bound A p s tp xp yp dp tb a}
    (h : @Input m d B t x y bound A p s tp xp yp dp tb a) (ops pk : ℕ) (ledger : Ledger a ops pk) :
    let r := C5.relax B t x bound A y
    ∃ b, Physical body a b ∧ SameOutside (changes B t bound A (x+y) dp tb) a b ∧
      Slots.At r.out tb b ∧ Ledger b (ops+r.localOps) (max pk r.peak) := by
  intro r
  obtain ⟨b,c,e,u,trial,inspect,charge,write,_,_,_,frame,cells,paid⟩ := body_stages h ops pk ledger
  have tail : Physical (seqs [commitCode]) e u := write.seq (Physical.skip _)
  have billTail := Physical.append (xs := billParts) (ys := [commitCode]) charge tail
  have decTail := Physical.append (xs := decisionParts) (ys := billParts++[commitCode]) inspect billTail
  have path := Physical.append (xs := trialParts) (ys := decisionParts++(billParts++[commitCode])) trial decTail
  exact ⟨u,path,frame,cells,paid⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
