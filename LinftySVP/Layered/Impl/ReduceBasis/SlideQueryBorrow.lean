import LinftySVP.Layered.Impl.ReduceBasis.SlideOracle
import LinftySVP.Layered.Impl.ReduceBasis.SlideArrayEntry
import LinftySVP.Layered.Impl.ReduceBasis.MVVectorPaths
import LinftySVP.Layered.Impl.ReduceBasis.MVLedgerPath
import LinftySVP.Layered.Impl.ReduceBasis.MVSeed

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQuery
open Algorithm Structured Kit ArrayKernel C5 MV
open ArrayAudit (facts)

structure Params (u : Memory) (rp dst p m d : ℕ) : Prop where
  desc : u 3=(rp : ℤ)
  answer : u 4=(dst : ℤ)
  src : u 5=(p : ℤ)
  rows : u 6=(m : ℤ)
  rank : u 7=(d : ℤ)

structure Room (rp dst p d : ℕ) : Prop where
  above : 257<rp
  desc : rp+5≤dst
  output : dst+d≤p

theorem seedBasis {m d} (p : ℕ) (B : Mat m d) (u : Memory) (h : Represents (facts (Rank.seed p B)) u) :
    SlideArray.Basis u p B := by
  let s := putAt (putAt ∅ 160 [m,d,2*d]) 164 [p,0,0,0,p+2*m*d]
  have atWord (i : Fin m) (j : Fin d) (b : Fin 2) (z : ℤ) (hz : (qs (B i j))[b.val]?=some z) :
      u (p+2*(i.val*d+j.val)+b.val)=z := by
    let k := i.val*(d*2)+(j.val*2+b.val)
    obtain ⟨ik,eq⟩ := List.getElem?_eq_some_iff.mp ((Plane.basis_word B i j b).trans hz)
    rw [show p+2*(i.val*d+j.val)+b.val=p+k by dsimp [k]; ring]
    exact h _ _ ((Plane.put_inside s p (basisData B) ik).trans (congrArg some eq))
  intro i j; exact ⟨atWord i j 0 _ rfl,atWord i j 1 _ rfl⟩


def setupOps : Ops := [.const 44 0,.const 45 1,.const 46 2,.add 160 6 44,.add 161 7 44,
  .add 162 7 7,.add 164 5 44,.add 170 4 44,.const 216 0]
def setupCells : Finset ℕ := {44,45,46,160,161,162,164,170,216}
def bankCells := Finset.Ico 10 257

def copyCode : Text := .seq (block setupOps) (copyZ 170 146)

structure Ready {m d} (B : Mat m d) (z : Coeff d) (rp dst p ops peak : ℕ) (v : Memory) : Prop where
  params : Params v rp dst p m d
  basis : BasisAt B p (2*d) v
  answer : CoeffAt v dst z
  result : v 170=(dst : ℤ)
  ledger : MV.Ledger v 0 peak
  work : v 218=(ops : ℤ)
  literals : Literals v

theorem copied {m d} (B : Mat m d) (z : Coeff d) (rp dst p src ops peak : ℕ) (v : Memory)
    (r : Room rp dst p d) (par : Params v rp dst p m d) (bas : SlideArray.Basis v p B)
    (sp : v 146=(src : ℤ)) (sv : CoeffAt v src z) (whereFrom : src=0 ∨ p+2*m*d≤ src)
    (price : v 218=(ops : ℤ)) (pk : v 217=(peak : ℤ)) :
    ∃ u, Physical copyCode v u ∧ SameOutside (bankCells ∪ words dst d) v u ∧ Ready B z rp dst p ops peak u := by
  let a := evalBlock setupOps v
  have setup := Physical.blockRun setupOps v (by simp [setupOps,Named.Op.lower])
  have fa : SameOutside setupCells v a := evalBlock_frame (by simp [setupCells,setupOps,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have lt := r.above
  have upl := r.desc
  have low := r.output
  have dpos : 257<dst := by omega
  have ppos : 257<p := by omega
  have src' : CoeffAt a src z := by
    rcases sv with h|⟨high,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨high,fun i => (fa _ (by simp [setupCells]; omega)).trans (h i)⟩
  have sz : a rank.val=(d : ℤ) := by simp [a,setupOps,rank,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,par.rank]
  have lit : Literals a := by simp [Literals,a,setupOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  have dest : a 170=(dst : ℤ) := by simp [a,setupOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,par.answer]
  have dis : ReadableDuring src dst d := by
    intro i hn; have hi := whereFrom.resolve_left hn
    simp [words]; omega
  obtain ⟨u,copy,fc,stored⟩ := copyZ_path 170 146 dst src z a dpos (by decide) (by decide) dest
    ((fa 146 (by decide)).trans sp) sz lit src' dis
  have keep (j : ℕ) (hj : 120≤j) (top : j<257) (nc : j≠ctl) : u j=a j :=
    fc _ (by simp [vecTemps,locals,words,nc]; omega)
  have lowReg (j : ℕ) (hj : j<10) : u j=v j :=
    (fc j (by simp [vecTemps,locals,words,show ctl=256 from rfl]; omega)).trans (fa _ (by simp [setupCells]; omega))
  have all : SameOutside (bankCells ∪ words dst d) v u :=
    (fa.mono ((show setupCells⊆bankCells by decide).trans Finset.subset_union_left)).trans
      (fc.mono (Finset.union_subset_union (by intro i hi; simp [vecTemps,locals,bankCells,show ctl=256 from rfl] at *; omega) (Finset.Subset.refl _)))
  have br : BasisAt B p (2*d) u := by
    refine ⟨?_,(keep _ (by decide) (by decide) (by decide)).trans sz,?_,?_,ppos,?_⟩
    · rw [keep _ (by decide) (by decide) (by decide)]
      simp [a,setupOps,rows,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,par.rows]
    · rw [keep _ (by decide) (by decide) (by decide)]
      simp [a,setupOps,basis,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,par.src]
    · rw [keep _ (by decide) (by decide) (by decide)]
      simp [a,setupOps,stride,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,par.rank,two_mul]
    · intro i j
      have e : p+i.val*(2*d)+2*j.val=p+2*(i.val*d+j.val) := by ring
      rw [e]
      exact keepPair all (by simp [bankCells,words]; omega) (by simp [bankCells,words]; omega) (bas i j)
  refine ⟨u,setup.seq copy,all,⟨(lowReg 3 (by decide)).trans par.desc,(lowReg 4 (by decide)).trans par.answer,
    (lowReg 5 (by decide)).trans par.src,(lowReg 6 (by decide)).trans par.rows,(lowReg 7 (by decide)).trans par.rank⟩,
    br,stored,(keep _ (by decide) (by decide) (by decide)).trans dest,⟨?_,?_⟩,?_,?_⟩
  · rw [keep _ (by decide) (by decide) (by decide)]
    simp [a,setupOps,ledger,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  · exact (keep 217 (by decide) (by decide) (by decide)).trans ((fa 217 (by decide)).trans pk)
  · exact (keep _ (by decide) (by decide) (by decide)).trans ((fa 218 (by decide)).trans price)
  · obtain ⟨z,o,t⟩ := lit
    refine ⟨?_,?_,?_⟩
    all_goals first
      | exact (fc _ (by simp [vecTemps,locals,words,show ctl=256 from rfl]; omega)).trans z
      | exact (fc _ (by simp [vecTemps,locals,words,show ctl=256 from rfl]; omega)).trans o
      | exact (fc _ (by simp [vecTemps,locals,words,show ctl=256 from rfl]; omega)).trans t

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideQuery
