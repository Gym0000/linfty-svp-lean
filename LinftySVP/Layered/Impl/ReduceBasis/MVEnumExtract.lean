import LinftySVP.Layered.Impl.ReduceBasis.MVEnumSettle
import LinftySVP.Layered.Impl.ReduceBasis.MVCounterFee

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

theorem extract_stages {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (A : Table d) (cap : A.size=n) (old : Slots.At A tb a) (j : Fin A.size) (q : ℚ) (z : Coeff d)
    (selected : Pop.Selected a (some (j.val,q,z))) (located : Pop.Located tb d n a)
    (k ops pk : ℕ) (left : a remaining.val=((k+1 : ℕ) : ℤ)) (cash : Ledger a ops pk) :
    let r := V.foldlM (C5.relax B t z q) (A.setIfInBounds j.val (some (z,false)))
    ∃ b c e, Physical (seqs settleParts) a b ∧ Physical neighbors b c ∧
      Physical (seqs (countFee remaining)) c e ∧
      (Frame B t V p s tp vp zp dp tb n b ∧ Slots.At (A.setIfInBounds j.val (some (z,false))) tb b ∧
        CoeffAt b zp z ∧ b Relax.u.val=(zp : ℤ) ∧ Rational.Pair b 182 q ∧ Ledger b ops pk) ∧
      SameOutside (coreWrites d n zp dp tb) a e ∧ Slots.At r.out tb e ∧
      r.out.size=n ∧ e remaining.val=(k : ℤ) ∧ Ledger e (ops+r.localOps+Walk.lastFee k) (max pk r.peak) := by
  intro r
  let key := Slots.atIndex tb d j.val
  let W := coreWrites d n zp dp tb
  have mem : key∈tableWords d n tb := by
    change key∈words tb (n*(d+1))
    rw [← cap]; simpa [key] using Slots.member tb j (k := 0) (Nat.zero_le d)
  have incW : settleWrites d zp key⊆W := by
    intro i hit
    rcases Finset.mem_union.mp hit with bank|heap
    · exact Finset.mem_union_left _ ((by decide : settleRegs⊆coreRegs) bank)
    · rcases Finset.mem_union.mp heap with word|word
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ word)
      · obtain rfl := Finset.mem_singleton.mp word
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ mem))
  obtain ⟨b,settle,ab,tab,cur,zpReg,score⟩ := settle_path h A cap old j q z selected located
  have hb := h.keep (ab.mono incW)
  have hi := h.layout.above
  have high : 257<key := by have := h.layout.residual; have := h.ordered; dsimp [key,Slots.atIndex]; omega
  have safe (r : R) (free : r.val∉settleRegs) : r.val∉settleWrites d zp key := by
    have := r.isLt; simp [settleWrites,words,free]; omega
  have leftB := (ab _ (safe remaining (by decide))).trans left
  have bill := cash.keep ab (safe ledger (by decide)) (safe peak (by decide))
  obtain ⟨c,visit,bc,table,size,paid⟩ := neighbors_path hb _ (by simpa using cap) tab z q cur zpReg score _ _ bill
  have hc := hb.keep (bc.mono (neighbor_sub ..))
  obtain ⟨e,tick,ce,ret,meter⟩ := countFee_path remaining k c _ _ (by decide) (by decide) (by decide)
    ((hb.neighbor_reg bc remaining (by decide)).trans leftB) hc.input.literals.2.1 paid
  exact ⟨b,c,e,settle,visit,tick,⟨hb,tab,cur,zpReg,score,bill⟩,
    ((ab.mono incW).trans (bc.mono (neighbor_sub ..))).trans
    (ce.mono ((show ({remaining.val,ledger.val,ctl} : Finset ℕ)⊆coreRegs by decide).trans Finset.subset_union_left)),
    table.keep ce (by decide),size,ret,meter⟩

theorem extract_path {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (A : Table d) (cap : A.size=n) (old : Slots.At A tb a) (j : Fin A.size) (q : ℚ) (z : Coeff d)
    (selected : Pop.Selected a (some (j.val,q,z))) (located : Pop.Located tb d n a)
    (k ops pk : ℕ) (left : a remaining.val=((k+1 : ℕ) : ℤ)) (cash : Ledger a ops pk) :
    let r := V.foldlM (C5.relax B t z q) (A.setIfInBounds j.val (some (z,false)))
    ∃ e, Physical extract a e ∧ SameOutside (coreWrites d n zp dp tb) a e ∧ Slots.At r.out tb e ∧
      r.out.size=n ∧ e remaining.val=(k : ℤ) ∧ Ledger e (ops+r.localOps+Walk.lastFee k) (max pk r.peak) := by
  intro r
  obtain ⟨_,_,e,settle,visit,tick,_,frame,table,size,ret,meter⟩ :=
    extract_stages h A cap old j q z selected located k ops pk left cash
  have prefixPath := Physical.append (xs := settleParts) (ys := [neighbors]) settle (visit.seq (Physical.skip _))
  have path := Physical.append (xs := settleParts++[neighbors]) (ys := countFee remaining) prefixPath tick
  exact ⟨e,path,frame,table,size,ret,meter⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
