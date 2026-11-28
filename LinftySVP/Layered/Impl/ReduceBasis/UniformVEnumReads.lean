import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumPath
import LinftySVP.Layered.Impl.ReduceBasis.MVRatioPath
import LinftySVP.Layered.Impl.ReduceBasis.MVScorePath

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps UniformPreparedScore

theorem getQU (dst base i : R) (p j : ℕ) (x : ℚ)
    (dn : (dst+1).val=dst.val+1) (dh : 49<dst.val) (bh : 49<base.val) :
    let P (u : Memory) := u base.val=(p : ℤ) ∧ u i.val=(j : ℤ) ∧ u 45=1 ∧
      ((p=0 ∧ x=0) ∨ (257<p ∧ Rational.Pair u (p+2*j) x))
    Fragment (getQ dst base i) (pairWrites dst) P (fun v => Rational.Pair v dst.val x) := by
  intro P
  by_cases null : p=0
  · subst p
    by_cases zx : x=0
    · subst x
      exact getQNullU dst base i P dn dh (fun u h => h.1)
    · exact vacuous (fun u h => by rcases h.2.2.2 with h|h <;> simp_all)
  by_cases hi : 257<p
  swap; · exact vacuous (fun u h => by rcases h.2.2.2 with h|h <;> tauto)
  have pair (u : Memory) (h : P u) : Rational.Pair u (p+2*j) x :=
    h.2.2.2.elim (fun z => (null z.1).elim) And.right
  let os : Ops := [.add aux i i,.add aux base aux] ++ qread dst aux
  have get : Fragment (block os) (pairWrites dst) P (fun _ => True) := by
    apply Fragment.uniformBlock (det := by simp [os,qread,Named.Op.lower])
    · intro u v h g
      have b49 : base.val≠49 := by omega
      have d49 : dst.val≠49 := by omega
      have d45 : 45≠dst.val := by omega
      have d48 : dst.val≠48 := by omega
      have value : ((p : ℤ)+(j+j)).toNat=p+2*j := by omega
      have next : ((p : ℤ)+(j+j)+1).toNat=p+2*j+1 := by omega
      have dl := dst.isLt
      simp [os,qread,aux,addr,one,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
        memoryAddresses,operands,Finsupp.update_apply,b49,d49.symm,d45,h.1,g.1,h.2.1,g.2.1,
        h.2.2.1,g.2.2.1,value,next,show p+2*j≠49 by omega,show p+2*j+1≠49 by omega,
        show p+2*j+1≠48 by omega,show p+2*j+1≠dst.val by omega,(pair u h).num,(pair v g).num,
        (pair u h).den,(pair v g).den]
    · intro u _
      exact ⟨evalBlock_frame (by simp [os,qread,aux,addr,one,pairWrites,locals,writesIn,Named.Op.lower,bank,Op.writeAddress,dn]),trivial⟩
  have res := Fragment.yes (a := block os) (b := block (qset dst 0)) (r := base) (x := (p : ℤ)) (by omega)
    (fun _ (h : P _) => h.1) get
  apply (UniformPreparedPick.both (t := getQ dst base i) res (Q := fun v => Rational.Pair v dst.val x) ?_).weaken
    (fun _ => id) (fun _ h => h.2)
  intro u h
  exact getQ_path dst base i u p j x dh dn (by omega) h.1 h.2.1 h.2.2.1 h.2.2.2

theorem metricReadU {m d} (B : Mat m d) (t : Point m) (z : Coeff d) (tr zr : R)
    (p s tp zp : ℕ) (i : Fin m) (th : 100≤tr.val) (zh : 100≤zr.val) :
    Fragment (.seq (positionRow 100 zr) (getQ 102 tr 100)) (locals 100 ∪ pairWrites 102)
      (fun u => MetricInput B t z tr zr p s tp zp u ∧ u 100=(i.val : ℤ))
      (fun v => Rational.Pair v 90 (position B z i) ∧ Rational.Pair v 102 (t i)) := by
  apply Path.fragment
  · intro u h
    obtain ⟨a,b,one,two,f,g,out⟩ := metric_inputs h.1 th zh i h.2
    exact ⟨_,one.seq two,(f.mono Finset.subset_union_left).trans (g.mono Finset.subset_union_right),out⟩
  intro a h
  obtain ⟨b,st,fr,_⟩ := Path.run (positionRowU B z i p s zp 100 zr (by decide) zh) a
    (fun j => ⟨(h j).1.matrix,(h j).1.vector,(h j).1.vectorPtr,(h j).2,(h j).1.literals⟩)
  have ctx j := (h j).1.keep (by decide : 100≤160) th zh (fr j)
  obtain ⟨c,rd,_,_⟩ := Path.run (getQU 102 tr 100 tp i.val (t i) (by decide) (by decide) (by omega)) b
    (fun j => ⟨(ctx j).pointPtr,(fr j 100 (by decide)).trans (h j).2,(ctx j).literals.2.1,(ctx j).point.cell i⟩)
  exact ⟨_,st.seq rd⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
