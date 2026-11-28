import LinftySVP.Layered.Impl.ReduceBasis.MVRelaxDecision

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def billParts : List Text := [coeffWidth u 140,coeffWidth v 141,
  block [.add widthArg wb wt,.add widthArg widthArg 140,.add widthArg widthArg 141,
    .add widthArg widthArg oldWidth],charge]
def chargeWrites : Finset ℕ := locals 67 ∪ {140,141,154} ∪ billWrites
def price {m d} (B : Mat m d) (t : Point m) (x y : Coeff d) (A : Table d) :=
  width B+pwidth t+zwidth x+zwidth y+priorWidth A[C5.parity (x+y)]?.join

theorem bill_path {m d B t x y lower A p s tp xp yp dst tb a}
    (h : @Input m d B t x y lower A p s tp xp yp dst tb a) (ops pk : ℕ) (old : Ledger a ops pk)
    (oldW : a oldWidth.val=(priorWidth A[C5.parity (x+y)]?.join : ℤ)) :
    ∃ b, Physical (seqs billParts) a b ∧ SameOutside chargeWrites a b ∧
      Ledger b (ops+arithmeticFee (price B t x y A)) (max pk (price B t x y A)) := by
  obtain ⟨b,wu,ab,xw⟩ := coeffWidth_path u 140 xp x a (by decide) (by decide) (by decide) (by decide)
    h.prices.literals h.prices.matrix.columns h.leftPtr h.left
  have toScratch {W : Finset ℕ} (le : W⊆registers) : W⊆scratch dst d := le.trans Finset.subset_union_left
  have hb := h.keep (ab.mono (toScratch (by decide)))
  obtain ⟨c,wv,bc,yw⟩ := coeffWidth_path v 141 yp y b (by decide) (by decide) (by decide) (by decide)
    hb.prices.literals hb.prices.matrix.columns hb.rightPtr hb.right
  let os : Ops := [.add widthArg wb wt,.add widthArg widthArg 140,.add widthArg widthArg 141,
    .add widthArg widthArg oldWidth]
  let e := evalBlock os c
  have sum := Physical.blockRun os c (by simp [os,Named.Op.lower])
  have ce := evalBlock_frame (d := ({154} : Finset ℕ)) (ops := os) (m := c) (by
    simp [os,widthArg,writesIn,Named.Op.lower,bank,Op.writeAddress])
  let W : Finset ℕ := locals 67 ∪ {140,141}
  have ac : SameOutside W a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have hc := h.keep (ac.mono (toScratch (by decide)))
  have bw : c 152=(width B : ℤ) := hc.prices.basisWidth
  have tw : c 153=(pwidth t : ℤ) := hc.prices.pointWidth
  have xx : c 140=(zwidth x : ℤ) := (bc 140 (by decide)).trans xw
  have yy : c 141=(zwidth y : ℤ) := yw
  have ow : c 193=(priorWidth A[C5.parity (x+y)]?.join : ℤ) := (ac _ (by decide)).trans oldW
  have arg : e widthArg.val=(price B t x y A : ℤ) := by
    simp [e,os,price,widthArg,wb,wt,oldWidth,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,bw,tw,xx,yy,ow]
  let E : Finset ℕ := W ∪ {154}
  have ae : SameOutside E a e := (ac.mono Finset.subset_union_left).trans (ce.mono Finset.subset_union_right)
  obtain ⟨g,bill,eg,out⟩ := charge_path e _ ops pk arg (old.keep ae (by decide) (by decide))
    ((h.keep (ae.mono (toScratch (by decide)))).prices.literals)
  exact ⟨_,wu.seq (wv.seq (sum.seq (bill.seq (Physical.skip _)))),(ae.mono (by decide)).trans (eg.mono (by decide)),out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
