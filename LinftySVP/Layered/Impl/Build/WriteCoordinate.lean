import LinftySVP.Layered.Impl.Build.RightWire
import LinftySVP.Layered.Impl.Merge.Signed

/-! Publish one exact coordinate of the right offset. In particular register 189
continues to hold the dimension across the Bézout kernel's use of register 40. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.Controller
open Algorithm Structured Model Kit

private def finishWords : Ops := [.store 185 22,.add 185 185 150,.store 185 23,.add 185 185 150,
  .add 195 195 150,.sub 197 197 150]

def coordinateWrites (p : ℕ) := Gamma.Arithmetic.normalizationWrites ∪ {20,21,185,195,197,p,p+1}

private theorem finish_words {w : Window} {m : Memory} (p q k : ℕ) (n d : ℤ)
    (dest : m 185 = p) (rhs : m 195 = q) (remaining : m 197 = (k+1 : ℕ))
    (one : m 150 = 1) (num : m 22 = n) (den : m 23 = d)
    (pos : 257 < p) (cap : p+2 ≤ w.hi) (qcap : q ≤ w.hi) (kcap : k+1 ≤ w.hi)
    (nw : bits n ≤ (w.env 0).width) (dw : bits d ≤ (w.env 0).width) :
    let u := evalBlock finishWords m
    Steps w (block finishWords) m u 6 ∧ SameOutside ({185,195,197,p,p+1} : Finset ℕ) m u ∧
      u p = n ∧ u (p+1) = d ∧ u 185 = (p+2 : ℕ) ∧ u 195 = (q+1 : ℕ) ∧ u 197 = k := by
  have bw := Merge.Rank.address_word w (show p+1 ≤ w.hi by omega)
  have kw := Merge.Rank.address_word w kcap
  have ow := Merge.Rank.address_word w (show 1 ≤ w.hi by omega)
  let tr : List Merge.Signed.Line := [.store 185 22 p n,.add 185 185 150 p 1,
    .store 185 23 (p+1) d,.add 185 185 150 (p+1 : ℕ) 1,.add 195 195 150 q 1,
    .sub 197 197 150 (k+1 : ℕ) 1]
  have aw' : addressBits p ≤ (w.env 0).width := Merge.Rank.address_word w (show p ≤ w.hi by omega)
  have bw' : bits ((p : ℤ)+1) ≤ (w.env 0).width := by exact_mod_cast bw
  have qw' : addressBits q ≤ (w.env 0).width := Merge.Rank.address_word w qcap
  have kw' : bits ((k : ℤ)+1) ≤ (w.env 0).width := by exact_mod_cast kw
  have ok : Merge.Signed.valid w {185,195,197,p,p+1} tr m := by
    simp (disch := omega) [tr,Merge.Signed.valid,Merge.Signed.Line.allowed,Merge.Signed.Line.put,
      Merge.Signed.Line.dest,Merge.Signed.Line.value,Merge.Signed.Line.add,Merge.Signed.Line.sub,
      Layered.Refines.Arithmetic.eval,Finsupp.update_apply,dest,rhs,remaining,one,num,den,
      aw',bw',qw',kw',ow,nw,dw] <;> (repeat' apply And.intro) <;> omega
  obtain ⟨safe,wr,ev⟩ := Merge.Signed.trace (by omega) ok
  change evalBlock finishWords m = _ at ev
  refine ⟨Steps.block _ safe,evalBlock_frame wr,?_⟩
  rw [ev]
  simp (disch := omega) [tr,Merge.Signed.replay,Merge.Signed.Line.put,Merge.Signed.Line.dest,Merge.Signed.Line.value,
    Merge.Signed.Line.add,Merge.Signed.Line.sub,Layered.Refines.Arithmetic.eval,Finsupp.update_apply] <;> omega

theorem write_coordinate_path {w : Window} {m : Memory} (N : ℤ) (D K p q k : ℕ) (positive : 0 < D)
    (num : m 201 = N) (den : m 186 = D) (zero : m 149 = 0) (one : m 150 = 1)
    (dest : m 185 = p) (rhs : m 195 = q) (remaining : m 197 = (k+1 : ℕ))
    (pLow : 257 < p) (pHigh : p+2 ≤ w.hi) (qHigh : q ≤ w.hi) (countHigh : k+1 ≤ w.hi)
    (nBound : N.natAbs ≤ K) (dBound : D ≤ K) (words : K.size ≤ (w.env 0).width) :
    let rat := Rat.normalize N D positive.ne'
    ∃ z j, Steps w writeCoordinate m z j ∧ j ≤ 32+30*N.natAbs.size ∧
      SameOutside (coordinateWrites p) m z ∧ z p = rat.num ∧ z (p+1) = (rat.den : ℤ) ∧
      z 185 = (p+2 : ℕ) ∧ z 195 = (q+1 : ℕ) ∧ z 197 = k ∧ z 189 = m 189 := by
  let ops : Ops := [copy 20 201,copy 21 186]
  have high : 256 < w.hi := by omega
  have nw : bits N ≤ (w.env 0).width := (Nat.size_le_size nBound).trans words
  have dw : addressBits D ≤ (w.env 0).width := (Nat.size_le_size dBound).trans words
  have zw : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have safe : safeBlock w ops m := by
    simp [ops,copy,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,Op.eval,
      Finsupp.update_apply,num,den,zero,nw,dw,zw]; omega
  have written : writesIn ({20,21} : Finset ℕ) ops m := by simp [ops,copy,writesIn,Named.Op.lower,bank,Op.writeAddress]
  let u := evalBlock ops m
  have uf : SameOutside ({20,21} : Finset ℕ) m u := evalBlock_frame written
  have args : u 20 = N ∧ u 21 = D := by
    simp [u,ops,copy,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,num,den,zero]
  obtain ⟨v,j,run,afford,fr,nn,dd⟩ := Gamma.Arithmetic.normalize_run (w := w) N D K positive args.1 args.2
    nBound dBound high words
  let rat := Rat.normalize N D positive.ne'
  have keep (r : ℕ) (h : 42 < r) (hl : r < 256) : v r = m r :=
    (fr r (by simp [Gamma.Arithmetic.normalizationWrites,ReduceBasis.Bezout.writes,show ctl = 256 from rfl]; omega)).trans
      (uf r (by simp; omega))
  have ratNum : bits rat.num ≤ (w.env 0).width := by
    change (Rat.normalize N D positive.ne').num.natAbs.size ≤ _
    rw [Rat.num_normalize]
    exact (Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)).trans nw
  have ratDen : bits (rat.den : ℤ) ≤ (w.env 0).width := by
    change (Rat.normalize N D positive.ne').den.size ≤ _
    rw [Rat.den_normalize]
    exact (Nat.size_le_size (Nat.div_le_self ..)).trans dw
  obtain ⟨last,ff,a,b,c,d,e⟩ := finish_words p q k rat.num rat.den ((keep 185 (by decide) (by decide)).trans dest)
    ((keep 195 (by decide) (by decide)).trans rhs) ((keep 197 (by decide) (by decide)).trans remaining)
    ((keep 150 (by decide) (by decide)).trans one) nn dd pLow pHigh qHigh countHigh ratNum ratDen
  let z := evalBlock finishWords v
  have all : SameOutside (coordinateWrites p) m z := (uf.mono (by
    intro i hi; simp [coordinateWrites] at *; tauto)).trans ((fr.mono Finset.subset_union_left).trans
    (ff.mono (by intro i hi; simp [coordinateWrites] at *; tauto)))
  refine ⟨z,_,(Steps.block ops safe).seq (run.seq last),by change 2+(j+6) ≤ _; omega,
    all,a,b,c,d,e,all 189 ?_⟩
  simp [coordinateWrites,Gamma.Arithmetic.normalizationWrites,ReduceBasis.Bezout.writes,show ctl = 256 from rfl]; omega

end LinftySVP.Layered.Main.Impl.Build.Controller
