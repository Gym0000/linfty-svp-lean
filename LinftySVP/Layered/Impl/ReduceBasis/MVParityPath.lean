import LinftySVP.Layered.Impl.ReduceBasis.MVVectorPaths
import LinftySVP.Layered.Impl.ReduceBasis.Parity

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

def keyWrites (dst : R) : Finset ℕ := insert dst.val (insert 80 (insert 81 Parity.writes))

theorem key_path {d} (z : Coeff d) (src dst : R) (p : ℕ) (m : Memory)
    (high : 257<p) (base : m src.val=(p : ℤ)) (ranked : m rank.val=(d : ℤ)) (lit : Literals m)
    (rep : ∀ i : Fin d, m (p+i.val)=z i) :
    ∃ v, Physical (keyOf src dst) m v ∧ SameOutside (keyWrites dst) m v ∧ v dst.val=(C5.parity z : ℤ) := by
  let os : Ops := [mov 80 src,mov 81 rank]
  let a := evalBlock os m
  obtain ⟨start, fr⟩ := Physical.blockFrame os m {80,81}
  have ap : a 80=(p : ℤ) := by
    simp [a,os,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,base,lit.1]
  have ad : a 81=(d : ℤ) := by
    change m 161=(d : ℤ) at ranked
    simp [a,os,mov,zero,rank,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ranked,lit.1]
  let W := d+∑ i : Fin d, bits (z i)
  let b : Budget := ⟨9*d+7,p+d,W⟩
  obtain ⟨u,run,same,value⟩ := Physical.exists_result b
    (P := fun u => SameOutside Parity.writes a u ∧ u 82=(C5.parity z : ℤ)) (by
      intro w fit
      have wd : W≤(w.env 0).width := fit.2
      have bitsZ (i : Fin d) : bits (z i)≤(w.env 0).width :=
        (Finset.single_le_sum (f := fun j => bits (z j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          ((Nat.le_add_left _ d).trans wd)
      obtain ⟨u,st,fr',out⟩ := Parity.run z ap ad high fit.1 ((Nat.le_add_right d _).trans wd) bitsZ
        (fun i => (fr _ (by simp; omega)).trans (rep i))
      exact ⟨u,_,st,le_rfl,fr',out⟩)
  have zz := (same 44 (by decide)).trans ((fr 44 (by decide)).trans lit.1)
  have last := Physical.instruction (mov dst 82) u (by simp [mov,Named.Op.lower])
  have abc : ({80,81} : Finset ℕ)⊆keyWrites dst := by intro i hi; simp [keyWrites] at hi ⊢; tauto
  have written : Parity.writes⊆keyWrites dst := by intro i hi; simp [keyWrites,hi]
  refine ⟨_,start.seq (run.seq (last.seq (Physical.skip _))),?_,?_⟩
  · simpa [mov,zero,Named.Op.lower,bank,Op.eval] using
      ((fr.mono abc).trans (same.mono written)).update (Finset.mem_insert_self dst.val _) (u 82+u 44)
  · simp [mov,zero,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,zz,value]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
