import LinftySVP.Layered.Impl.ReduceBasis.MVWalkFrame
import LinftySVP.Layered.Impl.ReduceBasis.MVSequence

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

theorem Physical.same {a b c t} (h : Physical t a b) (f : Physical t a c) : b=c := by
  obtain ⟨bd,p⟩ := h
  obtain ⟨_,st,_⟩ := p bd.window bd.fits_window
  exact f.memory st

namespace Walk
set_option maxRecDepth 12000

def faceParts := beforeFace ++ [Face.body]
def faceWrites (m xp : ℕ) := ((residualRegs ∪ {153,165}) ∪ Face.writes) ∪ words xp (2*m)

theorem face_path {m d B t V p s tp vp zp xp n a} (h : @Frame m d B t V p s tp vp zp xp n a)
    (z : Coeff d) (vec : CoeffAt a zp z) (ops pk : ℕ) (cash : Ledger a ops pk) :
    let x := t+position B z
    let r := C5.face B x V
    ∃ e, Physical (seqs faceParts) a e ∧ SameOutside (faceWrites m xp) a e ∧
      Face.Input B x V p s xp vp e ∧ CoeffAt e zp z ∧ Face.Selected r.out e ∧ Face.Borrow vp d V.length e ∧
      Ledger e (ops+r.localOps) (max pk r.peak) := by
  intro x r
  obtain ⟨b,prep,ab,prices,zb⟩ := prepare_face h z vec
  have hi : 257<xp := by have := h.layout.above; have := h.layout.residual; omega
  have ready := cash.keep ab
    (by simp [residualWrites,residualRegs,locals,words,ledger,show ctl=256 from rfl]; omega)
    (by simp [residualWrites,residualRegs,locals,words,peak,show ctl=256 from rfl]; omega)
  obtain ⟨e,face,be,selected,billed⟩ := Face.body_path B x V prices ops pk ready
  obtain ⟨g,face',borrow⟩ := Face.body_borrow prices
  obtain rfl := face'.same face
  have seq := Physical.append (xs := beforeFace) (ys := [Face.body]) prep (face.seq (Physical.skip _))
  have sub : residualWrites m xp ⊆ faceWrites m xp := Finset.union_subset_union Finset.subset_union_left (by rfl)
  have same := (ab.mono sub).trans (be.mono (Finset.subset_union_right.trans Finset.subset_union_left))
  exact ⟨_,seq,same,prices.keep be,zb.keep (by decide : 256≤257) (be.mono Face.bank_sub),selected,borrow,billed⟩

def arg {m d} (B : Mat m d) (x : Point m) (n : ℕ) (z v : Coeff d) := width B+pwidth x+n.size+zwidth z+zwidth v
def billParts : List Text := [coeffWidth current 140,coeffWidth Face.winner 141,bitLength scale 142,
  block [.add widthArg wb wt,.add widthArg widthArg 140,.add widthArg widthArg 141,.add widthArg widthArg 142],
  charge,block [mov 142 scale,.const 143 1]]
def chargeWrites : Finset ℕ := (locals 67 ∪ {140,141,142,143,154}) ∪ billWrites

theorem bill_path {m d B t V p s tp vp zp xp n a} (h : @Frame m d B t V p s tp vp zp xp n a)
    (x : Point m) (z : Coeff d) (v : ℚ × Coeff d) (sel : Face.Selected v a) (vec : CoeffAt a zp z)
    (width : a wt.val=(pwidth x : ℤ)) (ops pk : ℕ) (cash : Ledger a ops pk) :
    ∃ b, Physical (seqs billParts) a b ∧ SameOutside chargeWrites a b ∧ Rational.Pair b 142 (n : ℚ) ∧
      Ledger b (ops+arithmeticFee (arg B x n z v.2)) (max pk (arg B x n z v.2)) := by
  obtain ⟨ptr,wp,wv⟩ := sel.vector
  obtain ⟨b,first,ab,zw⟩ := coeffWidth_path current 140 zp z a (by decide) (by decide)
    (by decide) (by decide) h.literals h.matrix.columns h.currentPtr vec
  have litB := local_literals (ab.mono (show insert 140 (locals 67)⊆locals 141 by decide)) h.literals
  obtain ⟨c,second,bc,w⟩ := coeffWidth_path Face.winner 141 ptr v.2 b (by decide) (by decide)
    (by decide) (by decide) litB ((ab _ (by decide)).trans h.matrix.columns) ((ab _ (by decide)).trans wp)
    (wv.keep (by decide : 256≤257) (ab.mono (by decide)))
  have litC := local_literals (bc.mono (show insert 141 (locals 67)⊆locals 142 by decide)) litB
  obtain ⟨e,bits,ce,scaleBits⟩ := bitLength_path scale 142 c litC
  let three : Finset ℕ := locals 67 ∪ {140,141,142}
  have ac : SameOutside three a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have ae := ac.trans (ce.mono (by decide))
  change e 142=((c scale.val).natAbs.size : ℤ) at scaleBits
  have wbE : e 152=(C5.width B : ℤ) := (ae _ (by decide)).trans h.widthB
  have wtE : e 153=(pwidth x : ℤ) := (ae _ (by decide)).trans width
  have wzE : e 140=(zwidth z : ℤ) := (ce _ (by decide)).trans ((bc _ (by decide)).trans zw)
  have wvE : e 141=(zwidth v.2 : ℤ) := (ce _ (by decide)).trans w
  let os : Ops := [.add widthArg wb wt,.add widthArg widthArg 140,.add widthArg widthArg 141,.add widthArg widthArg 142]
  let f := evalBlock os e
  obtain ⟨sum, ef⟩ := Physical.blockFrame os e {154}
  have value : f widthArg.val=(arg B x n z v.2 : ℤ) := by
    simp [f,os,widthArg,wb,wt,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,wbE,wtE,wzE,wvE,
      scaleBits,(ac scale.val (by decide)).trans h.scaleVal,arg]; ring
  let early := three ∪ ({154} : Finset ℕ)
  have af : SameOutside early a f := (ae.mono Finset.subset_union_left).trans (ef.mono Finset.subset_union_right)
  obtain ⟨g,bill,fg,paid⟩ := charge_path f _ ops pk value (cash.keep af (by decide) (by decide))
    (local_literals (af.mono (by decide : early⊆locals 155)) h.literals)
  have ag : SameOutside chargeWrites a g := (af.mono (by decide)).trans (fg.mono (by decide))
  let move : Ops := [mov 142 scale,.const 143 1]
  obtain ⟨set, endF⟩ := Physical.blockFrame move g {142,143}
  have num : g 174=(n : ℤ) := (ag _ (by decide)).trans h.scaleVal
  have zz := (ag 44 (by decide)).trans h.literals.1
  refine ⟨_,first.seq (second.seq (bits.seq (sum.seq (bill.seq (set.seq (Physical.skip _)))))),
    ag.trans (endF.mono (by decide)),?_,paid.keep endF (by decide) (by decide)⟩
  constructor <;> simp [move,mov,scale,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zz,num]

end Walk
end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
