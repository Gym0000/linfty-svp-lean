import LinftySVP.Layered.Impl.ReduceBasis.MVRelaxLayout

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def trialParts : List Text := [addZ trial u v,keyOf trial key,scoreCode target trial,block (qmov q metric)]

def trialRegisters : Finset ℕ := locals 120 ∪ {188,189,191}
def trialArea (dp d : ℕ) := trialRegisters ∪ words dp d

theorem trial_stages {m d} {B : Mat m d} {t : Point m} {x y : Coeff d} {lo : ℚ} {A : Table d}
    {p s tp xp yp dst tb a} (h : Input B t x y lo A p s tp xp yp dst tb a) :
    ∃ b c e f, Physical (addZ trial u v) a b ∧ Physical (keyOf trial key) b c ∧
      Physical (scoreCode target trial) c e ∧ Physical (block (qmov q metric)) e f ∧
      (Input B t x y lo A p s tp xp yp dst tb b ∧ ∀ j : Fin d, b (dst+j.val)=(x+y) j) ∧
      MetricInput B t (x+y) target trial p s tp dst c ∧
      SameOutside (trialArea dst d) a f ∧ CoeffAt f dst (x+y) ∧
      f key.val=(C5.parity (x+y) : ℤ) ∧ Rational.Pair f q.val (C5.score B t (x+y)) := by
  have hi := h.placement.above
  obtain ⟨b,add,ab,w⟩ := addZ_path trial u v dst xp yp x y a hi (by decide) (by decide) (by decide)
    h.dest h.leftPtr h.rightPtr h.prices.matrix.columns h.prices.literals h.left h.right
    (ReadableDuring.left h.placement.left) (ReadableDuring.left h.placement.right)
  have ab' : SameOutside (scratch dst d) a b := ab.mono (Finset.union_subset_union (by decide : vecTemps⊆registers) (by rfl))
  have hb := h.keep ab'
  have values : ∀ j : Fin d, b (dst+j.val)=(x+y) j := w.elim (fun u => by omega) And.right
  obtain ⟨c,par,bc,index⟩ := key_path (x+y) trial key dst b hi hb.dest hb.prices.matrix.columns hb.prices.literals values
  have bcr := bc.mono (show keyWrites key⊆registers by decide)
  have hc := h.keep (ab'.trans (bcr.mono Finset.subset_union_left))
  have vec := w.keep (by decide : 256≤257) (bc.mono (by decide))
  have mat : MetricInput B t (x+y) target trial p s tp dst c :=
    ⟨hc.prices.matrix,hc.prices.point,vec,hc.prices.ptr,hc.dest,hc.prices.literals⟩
  obtain ⟨e,score,ce,val⟩ := score_path B t (x+y) target trial mat (by decide) (by decide)
  let os := qmov q metric
  have copy := Physical.blockRun os e (by simp [os,qmov,mov,Named.Op.lower])
  have ef := evalBlock_frame (d := ({188,189} : Finset ℕ)) (ops := os) (m := e) (by
    simp [os,q,qmov,mov,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have cf := (ce.mono (show locals 110⊆registers by decide)).trans (ef.mono (by decide))
  have ne := val.num
  have de : e 109=((C5.score B t (x+y)).den : ℤ) := val.den
  have lit := local_literals ce hc.prices.literals
  have narrow : SameOutside (trialArea dst d) a (evalBlock os e) := by
    have r₁ : SameOutside (trialArea dst d) a b := ab.mono (Finset.union_subset_union (by decide : vecTemps⊆trialRegisters) (by rfl))
    have r₂ : SameOutside (trialArea dst d) b c := bc.mono ((show keyWrites key⊆trialRegisters by decide).trans Finset.subset_union_left)
    have r₃ : SameOutside (trialArea dst d) c e := ce.mono ((show locals 110⊆trialRegisters by decide).trans Finset.subset_union_left)
    exact ((r₁.trans r₂).trans r₃).trans (ef.mono ((show ({188,189} : Finset ℕ)⊆trialRegisters by decide).trans Finset.subset_union_left))
  refine ⟨b,c,e,_,add,par,score,copy,⟨hb,values⟩,mat,narrow,
    vec.keep (by decide : 256≤257) (cf.mono (by decide)),(ef _ (by decide)).trans ((ce _ (by decide)).trans index),?_⟩
  constructor <;> simp [os,q,metric,qmov,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ne,de,lit.1]

theorem trial_path {m d} {B : Mat m d} {t : Point m} {x y : Coeff d} {lo : ℚ} {A : Table d}
    {p s tp xp yp dst tb a} (h : Input B t x y lo A p s tp xp yp dst tb a) :
    ∃ e, Physical (seqs trialParts) a e ∧ SameOutside (trialArea dst d) a e ∧ CoeffAt e dst (x+y) ∧
      e key.val=(C5.parity (x+y) : ℤ) ∧ Rational.Pair e q.val (C5.score B t (x+y)) := by
  obtain ⟨_,_,_,e,add,key,score,copy,_,_,frame,vec,index,value⟩ := trial_stages h
  exact ⟨e,add.seq (key.seq (score.seq (copy.seq (Physical.skip _)))),frame,vec,index,value⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Relax
