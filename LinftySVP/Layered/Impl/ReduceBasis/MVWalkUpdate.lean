import LinftySVP.Layered.Impl.ReduceBasis.MVWalkFace

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def moved {d} (n : ℕ) (z v : Coeff d) := z-(n : ℤ)•v
def lastFee (k : ℕ) := if k=0 then 1 else 0
def updateWrites (d zp : ℕ) := (vecTemps ∪ {177,216}) ∪ words zp d

theorem again_path {m d B t V p s tp vp zp xp n a} (h : @Frame m d B t V p s tp vp zp xp n a)
    (z : Coeff d) (v : ℚ × Coeff d) (vec : CoeffAt a zp z) (winner : Face.Selected v a)
    (borrow : Face.Borrow vp d V.length a) (k ops pk : ℕ) (left : a remaining.val=((k+1 : ℕ) : ℤ))
    (cash : Ledger a ops pk) :
    ∃ u, Physical again a u ∧ SameOutside (updateWrites d zp) a u ∧ u remaining.val=(k : ℤ) ∧
      CoeffAt u zp (moved n z v.2) ∧ Ledger u (ops+lastFee k) pk := by
  obtain ⟨ptr,addr,rep⟩ := winner.vector
  have hi := h.layout.above
  obtain ⟨b,update,ab,z'⟩ := subScaled_path current Face.winner scale zp ptr z v.2 n a hi
    (by decide) (by decide) (by decide) h.currentPtr addr h.scaleVal h.matrix.columns h.literals vec rep
    (borrow.safe addr h.layout.facets)
  have reg (r : R) (rh : 120≤r.val) := outside_cursor hi ab r rh
  have b177 := (reg remaining (by decide)).trans left
  have b45 := (vector_literals hi ab h.literals).2.1
  let c := b.update 177 (k : ℤ)
  have tick : Physical (op (dec remaining)) b c := by
    change b 177=((k+1 : ℕ) : ℤ) at b177
    simpa [c,op,dec,remaining,one,Named.Op.lower,bank,Op.eval,b177,b45] using Physical.instruction (dec remaining) b (by simp [dec,Named.Op.lower])
  have bc : SameOutside {177} b c := (SameOutside.refl _ _).update (by decide : 177∈({177} : Finset ℕ)) _
  have ac : SameOutside (updateWrites d zp) a c :=
    (ab.mono (Finset.union_subset_union (by decide : vecTemps⊆vecTemps ∪ {177,216}) (by rfl))).trans
      (bc.mono ((show ({177} : Finset ℕ)⊆vecTemps ∪ {177,216} by decide).trans Finset.subset_union_left))
  have cashC : Ledger c ops pk := (Ledger.mk ((reg ledger (by decide)).trans cash.1) ((reg peak (by decide)).trans cash.2)).keep bc (by decide) (by decide)
  have cur : CoeffAt c zp (moved n z v.2) := z'.keep (by decide : 256≤257) (bc.mono (by decide))
  have remC : c remaining.val=(k : ℤ) := by simp [c,remaining]
  cases k with
  | zero =>
    have off : ¬0 < c remaining.val := by rw [remC]; decide
    let op' := inc ledger
    let e := (op'.lower bank 0).eval c false
    have bump := Physical.instruction op' c (by simp [op',inc,Named.Op.lower])
    have cf : SameOutside {216,ctl} c (e.update ctl 1) :=
      ((SameOutside.refl _ _).update (by decide : 216∈({216,ctl} : Finset ℕ)) _).update (by decide) 1
    have incr := Physical.no (r := remaining) (a := (.skip : Text)) off bump
    have ofr : ({216,ctl} : Finset ℕ)⊆updateWrites d zp :=
      (show ({216,ctl} : Finset ℕ)⊆vecTemps ∪ {177,216} by decide).trans Finset.subset_union_left
    have c216 : c 216=(ops : ℤ) := cashC.1
    have c45 := (bc 45 (by decide)).trans b45
    refine ⟨_,update.seq (tick.seq (incr.seq (Physical.skip _))),ac.trans (cf.mono ofr),
      (cf _ (by decide)).trans remC,cur.keep (by decide : 256≤257) (cf.mono (by decide)),?_,(cf _ (by decide)).trans cashC.2⟩
    simp [e,op',ledger,inc,one,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl,c216,c45,lastFee]
  | succ j =>
    have on : 0 < c remaining.val := by rw [remC]; positivity
    refine ⟨c,update.seq (tick.seq ((Physical.yes (r := remaining) (b := op (inc ledger)) on (Physical.skip c)).seq
      (Physical.skip _))),ac,remC,cur,?_⟩
    simpa [lastFee] using cashC

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
