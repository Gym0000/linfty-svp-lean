import LinftySVP.Layered.Impl.Terminal.CoordinateHalts

/-! Store a two-word quotient record and its mask in the original ID slot.
Termination and label range need only a positive modulus. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination
open Algorithm Structured Kit

def quotientOps : Ops := [.mul 113 113 134,.mul 113 113 135,.mul 114 114 136,.ediv 113 113 114,.mul 113 113 137]
def keyOps : Ops := quotientOps++[.emod 113 113 134]
def publishOps : Ops := [.store 138 113,.add 138 138 Machine.one,.store 138 130,.add 138 138 Machine.one,
  .store 139 127,.add 139 139 Machine.one,.add 131 131 129,.add 130 130 Machine.one]
def finalOps := keyOps++publishOps
def publishRegs : Finset ℕ := {113,114,130,131,138,139}

private theorem key {p : ℕ} {m : Memory} (modulus : m 134=p) (pos : 0<p) :
    let u := evalBlock keyOps m
    ∃ k : ℕ, u 113=(k : ℤ) ∧ k<p ∧ SameOutside ({113,114}:Finset ℕ) m u := by
  let v := evalBlock quotientOps m
  have f := block_frame (D := {113,114}) quotientOps m (by decide)
  have pr : v 134=p := (f 134 (by decide)).trans modulus
  let res := v 113 % (p : ℤ)
  have sign : 0 ≤ res := Int.emod_nonneg _ (by omega)
  have small : res < (p : ℤ) := Int.emod_lt_of_pos _ (by omega)
  refine ⟨res.toNat,?_,by omega,block_frame _ _ (by decide)⟩
  rw [keyOps,Merge.Signed.eval_append]
  change evalBlock [.emod 113 113 134] v 113=_
  simp [evalBlock,Named.Op.lower,bank,Op.eval,pr,res,Int.toNat_of_nonneg sign]

theorem store_record {m : Memory} {p id out loc mask : ℕ} (modulus : m 134=p) (pos : 0<p)
    (oldID : m 130=id) (recPtr : m 138=out) (maskPtr : m 139=loc) (q : m 127=mask)
    (one : m 241=1) (low : 257 < out) (sep : out+1 < loc) :
    let u := evalBlock finalOps m
    ∃ k : ℕ, k<p ∧ RawPath (block finalOps) m u 14 ∧ SameOutside (publishRegs ∪ {out,out+1,loc}) m u ∧
      u out=(k : ℤ) ∧ u (out+1)=(id : ℤ) ∧ u loc=(mask : ℤ) ∧ u 130=((id+1 : ℕ) : ℤ) ∧
      u 138=((out+2 : ℕ) : ℤ) ∧ u 139=((loc+1 : ℕ) : ℤ) := by
  obtain ⟨v,keyEq,ks,f⟩ := key modulus pos
  let x := evalBlock keyOps m
  have i := (f 130 (by decide)).trans oldID
  have rp := (f 138 (by decide)).trans recPtr
  have mp := (f 139 (by decide)).trans maskPtr
  have maskVal := (f 127 (by decide)).trans q
  have inc := (f 241 (by decide)).trans one
  change x 113=(v : ℤ) at keyEq
  change x 130=(id : ℤ) at i
  change x 138=(out : ℤ) at rp
  change x 139=(loc : ℤ) at mp
  change x 127=(mask : ℤ) at maskVal
  change x 241=1 at inc
  have or₁ (i : ℕ) (h : i ≤ 256) : i ≠ out := by omega
  have or₂ (i : ℕ) (h : i ≤ 256) : i ≠ out+1 := by omega
  have lr (i : ℕ) (h : i ≤ 256) : i ≠ loc := by omega
  have ro₁ (i : ℕ) (h : i ≤ 256) : out ≠ i := (or₁ i h).symm
  have ro₂ (i : ℕ) (h : i ≤ 256) : out+1 ≠ i := (or₂ i h).symm
  have rl (i : ℕ) (h : i ≤ 256) : loc ≠ i := (lr i h).symm
  have before : writesIn (publishRegs ∪ {out,out+1,loc}) publishOps x := by
    simp (disch := omega) [publishOps,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,
      Finsupp.update_apply,rp,mp,inc,(by omega),publishRegs,or₁,or₂,lr]
  let u := evalBlock publishOps x
  have run := raw_block finalOps m (by decide)
  rw [finalOps,Merge.Signed.eval_append] at run ⊢
  refine ⟨v,ks,run,(f.mono (by intro a h; simp [publishRegs] at h ⊢; tauto)).trans (evalBlock_frame before),?_⟩
  change u out=_ ∧ u (out+1)=_ ∧ u loc=_ ∧ u 130=_ ∧ u 138=_ ∧ u 139=_
  simp (disch := omega) [u,publishOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rp,mp,i,inc,maskVal,
    keyEq,(by omega),or₁,or₂,lr,ro₁,ro₂,rl,show loc ≠ out by omega,show loc ≠ out+1 by omega,
    show out ≠ loc by omega,show out+1 ≠ loc by omega] <;> omega

end LinftySVP.Layered.Main.Impl.Terminal.Termination
