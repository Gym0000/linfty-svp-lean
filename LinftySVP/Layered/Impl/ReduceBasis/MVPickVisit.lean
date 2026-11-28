import LinftySVP.Layered.Impl.ReduceBasis.MVPickChoice
import LinftySVP.Layered.Impl.ReduceBasis.MVSequence

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pick
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 10000

def writes := locals 112 ∪ billWrites ∪ {139,144,145,146,147,148,149,154,216,217}
def visitWrites := (writes.erase 148).erase 149
def action {m d} (B : Mat m d) (x : Acc d) (z : Coeff d) :=
  arithmetic (width B+zwidth z) (prefer x (C5.score B 0 z) z)

theorem visit_path {m d p s vp i : ℕ} {v : Memory} (B : Mat m d) (z : Coeff d) (x : Run (Acc d))
    (mat : BasisAt B p s v) (lit : Literals v) (wid : v wb.val=(width B : ℤ))
    (ix : v 148=(i : ℤ)) (fac : v facets.val=(vp : ℤ)) (hi : 257<vp)
    (vec : CoeffAt v (vp+i*d) z) (prior : Chosen v x.out) (cash : Ledger v x.localOps x.peak) :
    let res := x >>= fun a => action B a z
    ∃ u, Physical step v u ∧ SameOutside visitWrites v u ∧ Chosen u res.out ∧ Ledger u res.localOps res.peak := by
  intro res
  let ptr := vp+i*d
  have high : 257<ptr := by dsimp [ptr]; omega
  let os : Ops := [.mul aux 148 rank,.add candidate facets aux]
  let a := evalBlock os v
  obtain ⟨init, va⟩ := Physical.blockFrame os v {49,147}
  have dim : v 161=(d : ℤ) := mat.columns
  have base : v 166=(vp : ℤ) := fac
  have atA : a candidate.val=(ptr : ℤ) := by
    simp [a,os,ptr,candidate,aux,rank,facets,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,dim,ix,base]
  have la := local_literals (va.mono (by decide : ({49,147} : Finset ℕ)⊆locals 150)) lit
  obtain ⟨b,score,ab,val⟩ := origin_score_path B z candidate (mat.keepBank va (by decide) (by decide))
    (vec.keep (by decide : 256≤257) (va.mono (by decide))) atA la (by decide)
  let T := ({49,147} : Finset ℕ)∪locals 110
  have vb : SameOutside T v b := (va.mono Finset.subset_union_left).trans (ab.mono Finset.subset_union_right)
  obtain ⟨e,fee,be,billed⟩ := coefficient_fee z candidate 139 b ptr (width B) x.localOps x.peak (by decide) (by decide) (by decide)
    (by decide) (by decide) (vec.keep (by decide : 256≤257) (vb.mono (by decide))) ((ab _ (by decide)).trans atA)
    ((vb _ (by decide)).trans mat.columns) ((vb _ (by decide)).trans wid) (local_literals (vb.mono (by decide : T⊆locals 150)) lit)
    (cash.keep vb (by decide) (by decide)) (by decide) (by decide)
  let U := T∪priceRegs 139
  have ve : SameOutside U v e := (vb.mono Finset.subset_union_left).trans (be.mono Finset.subset_union_right)
  have q := keepPair be (by decide) (by decide) val
  obtain ⟨u,finish,eu,post⟩ := choose_path x.out (prior.keep ve (by decide) (by decide) (by decide) (by decide)) high
    ((be _ (by decide)).trans ((ab _ (by decide)).trans atA)) q (vec.keep (by decide : 256≤257) (ve.mono (by decide)))
    (local_literals (ve.mono (by decide : U⊆locals 256)) lit)
  have tail := Physical.append (xs := pricedCoefficient candidate 139) (ys := [choose]) fee (finish.seq (Physical.skip _))
  exact ⟨_,init.seq (score.seq tail),(ve.mono (by decide)).trans (eu.mono (by decide)),post,billed.keep eu (by decide) (by decide)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pick
