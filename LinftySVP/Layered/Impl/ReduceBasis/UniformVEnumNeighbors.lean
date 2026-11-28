import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumRelax
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumNeighbors

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
set_option maxRecDepth 12000

private theorem facetPointerU (d vp i : ℕ) :
    Fragment (block [.mul Relax.v 200 rank,.add Relax.v facets Relax.v]) {184}
      (fun a => a 200=(i : ℤ) ∧ a rank.val=(d : ℤ) ∧ a facets.val=(vp : ℤ))
      (fun b => b 184=((vp+i*d : ℕ) : ℤ)) := by
  apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
  · intro a b h g
    simp [blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,Relax.v,h.1,g.1,h.2.1,g.2.1,h.2.2,g.2.2]
  · intro a h
    refine ⟨evalBlock_frame (by simp [Relax.v,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [evalBlock,Relax.v,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2.1,h.2.2,show facets.val≠184 by decide]

structure NeighborInput {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp dp tb n : ℕ)
    (z : Coeff d) (q : ℚ) (a : Memory) : Prop where
  frame : Enum.Frame B t V p s tp vp zp dp tb n a
  vector : CoeffAt a zp z
  pointer : a Relax.u.val=(zp : ℤ)
  lower : Rational.Pair a 182 q

theorem NeighborInput.keep {m d B t V p s tp vp zp dp tb n z q a b}
    (h : @NeighborInput m d B t V p s tp vp zp dp tb n z q a)
    (fr : SameOutside (Enum.neighborWrites d n dp tb) a b) : NeighborInput B t V p s tp vp zp dp tb n z q b := by
  have hi := h.frame.layout.above
  have zd := h.frame.layout.residual
  have td := h.frame.ordered
  refine ⟨h.frame.keep (fr.mono (Enum.neighbor_sub ..)),h.vector.untouched fr ?_,
    (h.frame.neighbor_reg fr Relax.u (by decide)).trans h.pointer,
    (h.frame.neighbor_reg fr 182 (by decide)).trans h.lower.num,(h.frame.neighbor_reg fr 183 (by decide)).trans h.lower.den⟩
  intro j
  have low : zp+j.val∉Enum.neighborRegs := fun hit => by
    have bank := (show Enum.neighborRegs⊆Face.bankArea by decide) hit; simp [Face.bankArea] at bank; omega
  simp [Enum.neighborWrites,low,Enum.auxWords,Enum.tableWords,words]; have := j.isLt; omega

theorem neighborsU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp dp tb n : ℕ)
    (z : Coeff d) (q : ℚ) (A : Table d) (cap : A.size=n) (ops pk : ℕ) :
    let r := V.foldlM (C5.relax B t z q) A
    Fragment Enum.neighbors (Enum.neighborWrites d n dp tb)
      (fun a => NeighborInput B t V p s tp vp zp dp tb n z q a ∧ Slots.At A tb a ∧ MV.Ledger a ops pk)
      (fun b => Slots.At r.out tb b ∧ r.out.size=n ∧ MV.Ledger b (ops+r.localOps) (max pk r.peak)) := by
  intro r
  let S := Enum.neighborsPrefix B t V z q A ops pk
  let K := NeighborInput B t V p s tp vp zp dp tb n z q
  let F := Enum.probeWrites d n dp tb
  let I (k : ℕ) (a : Memory) := K a ∧ Slots.At (S k).out tb a ∧ (S k).out.size=n ∧ MV.Ledger a (S k).localOps (S k).peak
  by_cases order : 257<zp ∧ zp+d≤dp ∧ dp+d≤tb
  swap; · exact UniformPreparedScore.vacuous (fun _ h => order ⟨h.1.frame.layout.above,h.1.frame.layout.residual,h.1.frame.ordered⟩)
  let os : Ops := [.mul Relax.v 200 rank,.add Relax.v facets Relax.v]
  let row := seqs [block os,Relax.body]
  have each (i : Fin V.length) : Fragment row F
      (fun a => I i.val a ∧ a 200=(i.val : ℤ) ∧ a 201=((V.length-i.val : ℕ) : ℤ) ∧ a 45=1) (I (i.val+1)) := by
    apply Path.certify
    intro a h
    obtain ⟨b,ptr,ab,yp⟩ := Path.run (facetPointerU d vp i.val) a (fun j =>
      ⟨(h j).2.1,(h j).1.1.frame.input.matrix.columns,(h j).1.1.frame.input.listPtr⟩)
    have toF : ({184} : Finset ℕ)⊆F := (show {184}⊆Enum.probeRegs by decide).trans Finset.subset_union_left
    have hb j := (h j).1.1.keep ((ab j).mono (toF.trans (Enum.probe_sub ..)))
    let a₀ := (S i.val).out
    have src j : Relax.Input B t z V[i] q a₀ p s tp zp (vp+i.val*d) dp tb (b j) := by
      let g := hb j
      exact ⟨g.frame.prices,g.frame.relaxLayout i,g.pointer,yp j,g.frame.trialPtr,g.frame.tablePtr,
        (h j).1.2.2.1 ▸ g.frame.cap,g.vector,g.frame.input.vecs i,g.lower,(h j).1.2.1.keep (ab j) (by decide)⟩
    obtain ⟨u,relax,bu,newTab⟩ := Path.run (relaxU B t z V[i] q a₀ p s tp zp (vp+i.val*d) dp tb
      (S i.val).localOps (S i.val).peak) b (fun j => ⟨src j,(h j).1.2.2.2.keep (ab j) (by decide) (by decide)⟩)
    have scope (sz : a₀.size=n) : Relax.changes B t q a₀ (z+V[i]) dp tb⊆F := by
      have b := Enum.relax_sub B t q a₀ (z+V[i]) dp tb
      rwa [sz] at b
    have au j := ((ab j).mono toF).trans ((bu j).mono (scope (h j).1.2.2.1))
    refine ⟨_,ptr.seq (relax.seq (Path.skip _)),au,fun j => ⟨(h j).1.1.keep ((au j).mono (Enum.probe_sub ..)),?_,?_,?_⟩⟩
    · simpa only [S,a₀,Enum.neighbors_next,Bind.bind] using (newTab j).1
    · simpa only [S,Enum.neighbors_next,Bind.bind,Enum.relax_size] using (h j).1.2.2.1
    · simpa only [S,a₀,Enum.neighbors_next,Bind.bind] using (newTab j).2
  have stable k {a b : Memory} (f : SameOutside (cursors 200 201) a b) (h : I k a) : I k b :=
    ⟨h.1.keep (f.mono (Finset.subset_union_left.trans Finset.subset_union_left)),h.2.1.keep f (by decide),
      h.2.2.1,h.2.2.2.keep f (by decide) (by decide)⟩
  have free (j : ℕ) (e : j=200 ∨ j=201 ∨ j=45) : j∉F := by
    rcases e with rfl|rfl|rfl <;> simp [F,Enum.probeWrites,Enum.probeRegs,Relax.registers,locals,Enum.auxWords,words,Enum.tableWords,show ctl=256 from rfl] <;> omega
  have path := UniformSupport.times 200 201 count row V.length I F (by decide) (by decide) (by decide)
    (by decide) (free _ (by simp)) (free _ (by simp)) (free _ (by simp)) (fun k _ _ => stable k) each
  let P (a : Memory) := K a ∧ Slots.At A tb a ∧ MV.Ledger a ops pk
  have raw := path.weaken (P' := P) (fun _ h => ⟨⟨h.1,h.2.1,cap,h.2.2⟩,h.1.frame.input.listLen,
    h.1.frame.input.literals.1,h.1.frame.input.literals.2.1⟩) (fun _ => id)
  exact (Runs.fromFragment raw).withSpec (fun _ h => Enum.neighbors_path h.1.frame A cap h.2.1 z q h.1.vector
    h.1.pointer h.1.lower ops pk h.2.2)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
