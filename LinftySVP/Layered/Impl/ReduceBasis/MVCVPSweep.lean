import LinftySVP.Layered.Impl.ReduceBasis.MVWalkBody
import LinftySVP.Layered.Impl.ReduceBasis.MVPower

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.CVP
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def priceHeaders : Finset ℕ := priceReads ∪ {166,167}
theorem keep_input {m d B t V p s tp vp a b D} (h : @Face.Input m d B t V p s tp vp a)
    (f : SameOutside D a b) (bank : D⊆Face.bankArea) (safe : ∀ i∈priceHeaders, i∉D) : Face.Input B t V p s tp vp b := by
  have old : Face.Raw B t V p s tp vp a := ⟨h.matrix,h.point,h.pointPtr,h.listPtr,h.listLen,h.above,h.vecs⟩
  have raw := old.keep f bank (fun i hi => safe _ ((by decide : ({160,161,162,164,165,166,167} : Finset ℕ)⊆priceHeaders) hi))
  exact ⟨raw.matrix,raw.point,raw.pointPtr,raw.listPtr,raw.listLen,raw.above,raw.vecs,(f _ (safe _ (by decide))).trans h.basisWidth,
    (f _ (safe _ (by decide))).trans h.pointWidth,(f _ (safe _ (by decide))).trans h.literals.1,
    (f _ (safe _ (by decide))).trans h.literals.2.1,(f _ (safe _ (by decide))).trans h.literals.2.2⟩

def sweep := Named.Stmt.whilePos levels (seqs [Walk.body,block [.ediv Walk.scale Walk.scale two,dec levels]])
def sweepRegs := Walk.bodyRegs ∪ {174,178}
def sweepWrites (m d zp xp : ℕ) := sweepRegs ∪ (words zp d ∪ words xp (2*m))

theorem sweep_path {m d B t V p s tp vp zp xp a} (input : @Face.Input m d B t V p s tp vp a)
    (layout : Walk.Arrangement B V p s tp vp zp xp) (z : Coeff d) (vec : CoeffAt a zp z)
    (n scale ops pk : ℕ) (nReg : a levels.val=(n : ℤ)) (scaleReg : a Walk.scale.val=(scale : ℤ))
    (fuel : a Walk.fuel.val=((2^d : ℕ) : ℤ)) (cur : a current.val=(zp : ℤ)) (res : a residual.val=(xp : ℤ))
    (cash : Ledger a ops pk) :
    let r := Dyadic.descend B V t n scale z
    ∃ u, Physical sweep a u ∧ SameOutside (sweepWrites m d zp xp) a u ∧ CoeffAt u zp r.out ∧
      Ledger u (ops+r.localOps) (max pk r.peak) ∧ Face.Input B t V p s tp vp u := by
  induction n generalizing a z scale ops pk with
  | zero =>
    intro r
    have off : ¬0 < a levels.val := by rw [nReg]; decide
    have fr := (SameOutside.refl ({ctl} : Finset ℕ) a).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    have toAll : ({ctl} : Finset ℕ)⊆sweepWrites m d zp xp := (show ({ctl} : Finset ℕ)⊆sweepRegs by decide).trans Finset.subset_union_left
    exact ⟨_,Physical.stop off,fr.mono toAll,vec.bank fr (by decide),by
      simpa [r,Dyadic.descend,Pure.pure,paid] using cash.keep fr (by decide) (by decide),keep_input input fr (by decide) (by decide)⟩
  | succ n ih =>
    intro r
    let w := C5.walk B V t scale (2^d) z
    obtain ⟨b,walk,ab,zB,bill,hb⟩ := Walk.body_path input layout scale (2^d) z cur res scaleReg fuel vec ops pk cash
    have reg (p : R) (free : p.val∉Walk.bodyRegs) := Walk.body_reg layout.above layout.residual ab p free
    have sc : b 174=(scale : ℤ) := (reg Walk.scale (by decide)).trans scaleReg
    have lv : b 178=((n+1 : ℕ) : ℤ) := (reg levels (by decide)).trans nReg
    let os : Ops := [.ediv Walk.scale Walk.scale two,dec levels]
    let c := evalBlock os b
    let e := c.update ctl 1
    obtain ⟨tick, bc⟩ := Physical.blockFrame os b {174,178,ctl}
    have be := bc.update (by decide : ctl∈({174,178,ctl} : Finset ℕ)) 1
    have lenE : e levels.val=(n : ℤ) := by
      simp [e,c,os,Walk.scale,levels,dec,one,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
        show ctl=256 from rfl,lv,hb.literals.2.1]
    have scE : e Walk.scale.val=((scale/2 : ℕ) : ℤ) := by
      simp [e,c,os,Walk.scale,levels,dec,two,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
        show ctl=256 from rfl,sc,hb.literals.2.2]
    have eReg (i : R) (free : i.val∉({174,178,ctl} : Finset ℕ)) (other : i.val∉Walk.bodyRegs) := (be i.val free).trans (reg i other)
    obtain ⟨u,tail,eu,out,paid,price⟩ := ih (keep_input hb be (by decide) (by decide)) w.out
      (zB.bank be (by decide)) (scale/2) _ _ lenE scE ((eReg Walk.fuel (by decide) (by decide)).trans fuel)
      ((eReg current (by decide) (by decide)).trans cur) ((eReg residual (by decide) (by decide)).trans res)
      (bill.keep be (by decide) (by decide))
    have bd : Walk.bodyWrites m d zp xp⊆sweepWrites m d zp xp := Finset.union_subset_union Finset.subset_union_left (by rfl)
    have ee := (ab.mono bd).trans (be.mono ((show ({174,178,ctl} : Finset ℕ)⊆sweepRegs by decide).trans Finset.subset_union_left))
    have on : 0 < a levels.val := by rw [nReg]; positivity
    refine ⟨u,Physical.more on (walk.seq (tick.seq (Physical.skip _))) tail,ee.trans eu,out,?_,price⟩
    simpa [r,Dyadic.descend,w,Bind.bind,Nat.add_assoc,max_assoc] using paid

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.CVP
