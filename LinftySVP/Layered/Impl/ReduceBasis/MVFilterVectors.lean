import LinftySVP.Layered.Impl.ReduceBasis.MVFilter
import LinftySVP.Layered.Impl.ReduceBasis.MVVectorPaths

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit C5 ArrayKernel

def negative := times 116 117 rank (seqs [getZ 118 member 116,op (.sub 118 zero 118),setZ vec 116 118])
def difference := times 116 117 rank (seqs [getZ 118 member 116,getZ 119 vec 116,
  block [.add 118 118 118,.sub 118 118 119],setZ diff 116 118])

theorem negative_path {d sp dp : ℕ} {m : Memory} (z : Coeff d) (hi : 257<dp) (src : m member.val=(sp : ℤ))
    (dst : m vec.val=(dp : ℤ)) (dim : m rank.val=(d : ℤ)) (lit : Literals m) (data : CoeffAt m sp z) (safe : ReadableDuring sp dp d) :
    ∃ u, Physical negative m u ∧ SameOutside (vecTemps∪words dp d) m u ∧ CoeffAt u dp (-z) := by
  refine vectorOutput hi (vectorLoop dp hi (-z) _ m dim lit ?_)
  intro i a fr ix
  obtain ⟨b,get,ab,val⟩ := fetchDuring (sh := 118) hi member (by decide) src z data i safe fr ix
  let e := b.update 118 (b 44-b 118)
  have negate : Physical (op (.sub 118 zero 118)) b e := Physical.instruction _ _ (by simp [Named.Op.lower])
  have zz : b 44=0 := (ab _ (by decide : 44∉insert 118 (locals 50))).trans (vector_literals hi fr lit).1
  have az := (ab.mono (show insert 118 (locals 50)⊆vecBodyTemps by decide)).update (by decide : 118∈vecBodyTemps) (b 44-b 118)
  have digit : e 118=(-z) i := by change b 118=z i at val; simp [e,Finsupp.update_apply,zz,val]
  obtain ⟨u,set,frame,out⟩ := storeDuring hi vec (by decide) dst fr az ix digit
  exact ⟨_,get.seq (negate.seq (set.seq (Physical.skip _))),frame,out⟩

theorem difference_path {d sp zp dp : ℕ} {m : Memory} (x z : Coeff d) (hi : 257<dp) (xp : m member.val=(sp : ℤ))
    (zz : m vec.val=(zp : ℤ)) (dst : m diff.val=(dp : ℤ)) (dim : m rank.val=(d : ℤ)) (lit : Literals m)
    (X : CoeffAt m sp x) (Z : CoeffAt m zp z) (sx : ReadableDuring sp dp d) (sz : ReadableDuring zp dp d) :
    ∃ u, Physical difference m u ∧ SameOutside (vecTemps∪words dp d) m u ∧ CoeffAt u dp ((2 : ℤ) • x-z) := by
  let v := (2 : ℤ) • x-z
  refine vectorOutput hi (vectorLoop dp hi v _ m dim lit ?_)
  intro i a fr ix
  obtain ⟨b,c,get,getZ,ac,xx,zval⟩ := fetchPairDuring hi member vec (by decide) (by decide) xp zz X Z i sx sz fr ix
  let os : Ops := [.add 118 118 118,.sub 118 118 119]
  let e := evalBlock os c
  obtain ⟨math, ce⟩ := Physical.blockFrame os c vecBodyTemps
  have digit : e 118=v i := by
    change e 118=(2 : ℤ)*x i-z i
    simp [e,os,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,xx,zval,two_mul]
  obtain ⟨u,set,frame,out⟩ := storeDuring hi diff (by decide) dst fr (ac.trans ce) ix digit
  exact ⟨_,get.seq (getZ.seq (math.seq (set.seq (Physical.skip _)))),frame,out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
