import LinftySVP.Layered.Impl.ReduceBasis.SlideQueryCharge

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQuery
open Algorithm Structured Kit ArrayKernel C5 MV
open ArrayAudit (facts)

def code {o : Oracle} (s : SlideOracle.Interface o) : Text :=
  .seq s.code (.seq copyCode (.seq chargeCode recordCode))


theorem decode {m d} (B : Mat m d) (z : Coeff d) (rp dst p work fee pk : ℕ) (u : Memory)
    (r : Room rp dst p d) (pub : Published rp dst p m d work fee u)
    (b : SlideArray.Basis u p B) (vec : ∀ i, u (dst+i.val)=z i) (l : MV.Ledger u fee pk) :
    SlideOracle.decode u d=⟨z,fee,[⟨m,d,B,z,work⟩],pk⟩ := by
  have high := r.above
  have stop := r.desc
  have bp : ConditionPort.readBasis u p m d=B := by
    funext i j; exact Gram.wordRat_of (b i j)
  obtain ⟨m₁,d₁,b₁,z₁,w₁⟩ := pub.fields
  have logicalRecord : ConditionPort.readQuery u rp=⟨m,d,B,z,work⟩ := by
    let pack (height rank matrix vector bill : ℤ) : Query :=
      ⟨height.toNat,rank.toNat,ConditionPort.readBasis u matrix.toNat height.toNat rank.toNat,
        fun i => u (vector.toNat+i.val),bill.toNat⟩
    change pack (u rp) (u (rp+1)) (u (rp+2)) (u (rp+3)) (u (rp+4))=_
    rw [m₁,d₁,b₁,z₁,w₁]
    change Query.mk m d (ConditionPort.readBasis u p m d) (fun i => u (dst+i.val)) work=_
    rw [bp,funext vec]
  have ans : SlideOracle.answer u d=z := by
    funext i; simp [SlideOracle.answer,SlideOracle.answerPtr,pub.answer,show dst≠0 by omega,vec]
  have ops : u 216=(fee : ℤ) := l.1
  have peak : u 217=(pk : ℤ) := l.2
  simp [SlideOracle.decode,ConditionPort.queriesPtr,ConditionPort.queriesLen,MV.ledger,MV.peak,
    pub.queries,pub.count,ops,peak,ans,logicalRecord]


end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQuery
