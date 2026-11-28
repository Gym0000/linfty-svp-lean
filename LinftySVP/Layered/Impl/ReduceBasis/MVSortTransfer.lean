import LinftySVP.Layered.Impl.ReduceBasis.MVSortRecords

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
open Algorithm Structured Kit C5 ArrayKernel

def transferRegs (r : R) : Finset ℕ := {48,94,95,96,r.val}

/-- Copy score and payload as one record. The source cursor changes only
after the third word has actually been read and stored. -/
theorem transfer_path (src ix : R) (old out i : ℕ) (key : Key) (m : Memory)
    (srcH : 200 ≤ src.val) (ixH : 200 ≤ ix.val) (high : 257 < old) (highOut : 257 < out)
    (sep : old+3 ≤ out ∨ out+3 ≤ old) (ptr : m src.val=(old : ℤ)) (dst : m wp.val=(out : ℤ)) (idx : m ix.val=(i : ℤ))
    (lit : Literals m) (data : Record m old key) :
    ∃ b, Physical (transfer src ix) m b ∧ SameOutside (transferRegs ix∪Finset.Ico out (out+3)) m b ∧
      Record b out key ∧ b ix.val=((i+1 : ℕ) : ℤ) := by
  let a := evalBlock (qread 94 src) m
  let b := evalBlock (qwrite wp 94) a
  let tail : Ops := [.add addr src two,.load 96 addr,.add addr wp two,.store addr 96,inc ix]
  let c := evalBlock tail b
  obtain ⟨ma,q⟩ := fetch_score 94 src m old key.1 high (by decide) ptr (by omega) (by decide) lit.2.1 data.value
  obtain ⟨ab,pair⟩ := save_score wp 94 a out key.1 highOut (by decide) ((ma _ (by decide)).trans dst)
    (by decide) ((ma _ (by decide)).trans lit.2.1) q
  let G : Finset ℕ := {48,94,95,out,out+1}
  have mb : SameOutside G m b := (ma.mono (by intro j h; simp (disch := omega) [G] at h ⊢; tauto)).trans (ab.mono (by intro j h; simp (disch := omega) [G] at h ⊢; tauto))
  have register (r : R) (h : 200 ≤ r.val) := mb r.val (by have := r.isLt; simp (disch := omega) [G]; omega)
  have p := (register src srcH).trans ptr
  have w : b 223=(out : ℤ) := (register wp (by decide)).trans dst
  have count := (register ix ixH).trans idx
  have twoB := (mb 46 (by simp (disch := omega) [G]; omega)).trans lit.2.2
  have oneB := (mb 45 (by simp (disch := omega) [G]; omega)).trans lit.2.1
  have payload := (mb (old+2) (by simp (disch := omega) [G]; omega)).trans data.ptr
  have inPos : ((old : ℤ)+2).toNat=old+2 := by omega
  have outPos : ((out : ℤ)+2).toNat=out+2 := by omega
  have endF : SameOutside ({48,96,ix.val,out+2} : Finset ℕ) b c := evalBlock_frame (by
    simp (disch := omega) [tail,addr,two,inc,wp,writesIn,Op.writeAddress,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,p,w,twoB,outPos,ite_eq_right])
  let D := transferRegs ix∪Finset.Ico out (out+3)
  have covered (j : ℕ) (h : j=out ∨ j=out+1 ∨ j=out+2) : j∈D := Finset.mem_union_right _ (by simp; omega)
  have f : SameOutside D m c := by
    apply (mb.mono ?_).trans (endF.mono ?_)
    · intro j hit
      by_cases e : j=out ∨ j=out+1 ∨ j=out+2
      · exact covered j e
      · apply Finset.mem_union_left; simp (disch := omega) [G] at hit; simp (disch := omega) [transferRegs]; tauto
    · intro j hit
      by_cases e : j=out ∨ j=out+1 ∨ j=out+2
      · exact covered j e
      · apply Finset.mem_union_left; simp at hit; simp (disch := omega) [transferRegs]; tauto
  have path := Physical.blockRun (qread 94 src++qwrite wp 94++tail) m (by simp (disch := omega) [tail,qread,qwrite,inc,Named.Op.lower])
  have st : Physical (transfer src ix) m c := by simpa only [transfer,tail,c,b,a,eval_append,List.append_assoc] using path
  have vals : c (out+2)=key.2 ∧ c ix.val=((i+1 : ℕ) : ℤ) := by
    constructor <;> simp (disch := omega) [c,tail,addr,two,one,inc,wp,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,p,w,count,twoB,oneB,inPos,outPos,payload,ite_eq_right] <;> omega
  exact ⟨c,st,f,⟨keepPair endF (by simp; omega) (by simp; omega) pair,vals.1⟩,vals.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
