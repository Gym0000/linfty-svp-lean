import LinftySVP.Layered.Impl.ReduceBasis.MVHeightCore

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def restoreRegs : Finset ℕ := {162,164,165,166,167,168}
structure Returned (a b : Memory) : Prop where
  basis : b MV.basis.val=a MV.basis.val
  stride : b MV.stride.val=a MV.stride.val
  facets : b MV.facets.val=a MV.facets.val
  count : b MV.count.val=a MV.count.val
  arena : b MV.arena.val=a MV.arena.val
  target : b MV.target.val=a MV.target.val

theorem restore_path (a b : Memory) (h : Saved a b) (lit : Literals b) :
    ∃ c, Physical restore b c ∧ SameOutside restoreRegs b c ∧ Returned a c := by
  let os : Ops := [mov basis 222,mov stride 223,mov facets 224,mov count 225,mov arena 226,mov target 227]
  obtain ⟨st, fr⟩ := Physical.blockFrame os b restoreRegs
  refine ⟨_,st,fr,?_⟩
  constructor <;> simp [os,mov,zero,basis,stride,facets,count,arena,target,evalBlock,Named.Op.lower,bank,Op.eval,
    Finsupp.update_apply,lit.1] <;> first | exact h.b | exact h.s | exact h.v | exact h.n | exact h.a | exact h.t

def writes := frontRegs ∪ sumRegs ∪ restoreRegs ∪ fuelRegs

/-- From an arbitrary active row stride, recompute the prefix GS heights.
The final squared height, required fuel, and restored descriptors belong to
one execution. The workspace consists of the dense Gram ABI at cp. -/
theorem path {m r} (B : Mat m (r+1)) (p s cp : ℕ) (v : Memory) (mat : BasisAt B p s v)
    (ptr : v arena.val=(cp : ℤ)) (high : 257<cp) (sep : ∀ (i : Fin m) (j : Fin (r+1)), p+i.val*s+2*j.val+1<cp)
    (lit : Literals v) :
    ∃ u, Physical code v u ∧ SameOutside (writes∪work cp m (r+1)) v u ∧ Returned v u ∧ Literals u ∧
      Rational.Pair u square.val (gsSq B (Fin.last r)) ∧ u fuel.val=(C5.layerFuel B : ℤ) := by
  obtain ⟨b,gram,vb,saved,lb,_,ranked,sp,table⟩ := gram_setup B p s cp v mat ptr high sep lit
  have sb : 257<Gram.baseS cp m (r+1) := by simp [Gram.baseS,Gram.baseG]; omega
  obtain ⟨c,sum,bc,total,last⟩ := sum_path B _ b sb sp ranked lb table
  have lc := local_literals (bc.mono (show sumRegs⊆locals 206 by decide)) lb
  obtain ⟨e,back,ce,ret⟩ := restore_path v c (saved.keep bc (by decide)) lc
  have le := local_literals (ce.mono (show restoreRegs⊆locals 169 by decide)) lc
  have eLast := keepPair ce (by decide) (by decide) last
  obtain ⟨u,price,eu,answer⟩ := fuel_path B e le (keepPair ce (by decide) (by decide) total) eLast
  have fin := Physical.append (xs := [restore]) (ys := fuelParts) (back.seq (Physical.skip _)) price
  have mid := Physical.append (xs := sumParts) (ys := [restore]++fuelParts) sum fin
  have full := Physical.append (xs := gramParts) (ys := sumParts++([restore]++fuelParts)) gram mid
  let D := writes∪work cp m (r+1)
  have widen {F : Finset ℕ} (incl : F⊆writes) : F⊆D := incl.trans Finset.subset_union_left
  have fr : SameOutside D v u := (((vb.mono (Finset.union_subset_union (by decide : frontRegs⊆writes) (by rfl))).trans
    (bc.mono (widen (by decide)))).trans (ce.mono (widen (by decide)))).trans (eu.mono (widen (by decide)))
  exact ⟨u,full,fr,⟨(eu _ (by decide)).trans ret.basis,(eu _ (by decide)).trans ret.stride,(eu _ (by decide)).trans ret.facets,
    (eu _ (by decide)).trans ret.count,(eu _ (by decide)).trans ret.arena,(eu _ (by decide)).trans ret.target⟩,
    local_literals (eu.mono (show fuelRegs⊆locals 231 by decide)) le,keepPair eu (by decide) (by decide) eLast,answer⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Height
