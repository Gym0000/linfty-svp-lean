import LinftySVP.Layered.Impl.ReduceBasis.MVEnumLoop

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

theorem loop_path {m d B t V p s tp vp zp dp tb n a} (h : @Frame m d B t V p s tp vp zp dp tb n a)
    (f : ℕ) (A : Table d) (cap : A.size=n) (tab : Slots.At A tb a) (ops pk : ℕ)
    (fuel : a remaining.val=(f : ℤ)) (cash : Ledger a ops pk) :
    let r := C5.enumerateLoop B V t f A
    ∃ b, Physical loop a b ∧ SameOutside (coreWrites d n zp dp tb) a b ∧ Slots.At r.out tb b ∧
      r.out.size=n ∧ Ledger b (ops+r.localOps) (max pk r.peak) := by
  intro r
  cases f with
  | succ k =>
    obtain ⟨b,run,ab,out,sz,price⟩ := repeat_path h k A cap tab ops pk fuel cash
    exact ⟨b,Physical.yes (r := remaining) (by rw [fuel]; positivity) run,ab,out,sz,price⟩
  | zero =>
    have off : ¬0 < a remaining.val := by rw [fuel]; decide
    let op' := inc ledger
    let b := ((op'.lower bank 0).eval a false).update ctl 1
    have pay := Physical.instruction op' a (by simp [op',inc,Named.Op.lower])
    have fr : SameOutside {216,ctl} a b :=
      ((SameOutside.refl _ _).update (by decide : 216∈({216,ctl} : Finset ℕ)) _).update (by decide) 1
    have old : a 216=(ops : ℤ) := cash.1
    refine ⟨b,Physical.no (r := remaining) off pay,fr.mono ((show ({216,ctl} : Finset ℕ)⊆coreRegs by decide).trans Finset.subset_union_left),
      tab.keep fr (by decide),cap,?_,?_⟩
    · simp [r,C5.enumerateLoop,C5.paid,b,op',inc,ledger,one,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
        show ctl=256 from rfl,h.input.literals.2.1,old]
    · simpa [r,C5.enumerateLoop,C5.paid] using (fr peak.val (by decide)).trans cash.2

def prepRegs : Finset ℕ := {48,49,52,169,170,171,186,187,198,ctl}
def firstSlot (zp m d : ℕ) := zp+d+2*m+d
def valuesBase (zp m d n : ℕ) := firstSlot zp m d+n*(d+1)

theorem addresses_path {m d B t V p s tp vp zp a} (h : @Face.Input m d B t V p s tp vp a)
    (layout : Walk.Arrangement B V p s tp vp zp (zp+d)) (arenaIn : a arena.val=(zp : ℤ)) :
    ∃ b, Physical addresses a b ∧ SameOutside prepRegs a b ∧
      Frame B t V p s tp vp zp (zp+d+2*m) (firstSlot zp m d) (2^d) b ∧ b residual.val=((zp+d : ℕ) : ℤ) ∧
      b output.val=(valuesBase zp m d (2^d) : ℤ) := by
  obtain ⟨b,buf,ab,z,x,trialPtr⟩ := array_buffers a zp m d arenaIn h.matrix.height h.matrix.columns h.literals
  have hb := CVP.keep_input h ab (by decide) (by decide)
  obtain ⟨c,pow,bc,capacity⟩ := powerTwo_path rank slots d b hb.matrix.columns hb.literals (by decide) (by decide)
  have hc := CVP.keep_input hb bc (by decide) (by decide)
  let os : Ops := [.add table trial rank,.add addr rank one,.mul addr slots addr,.add output table addr]
  let e := evalBlock os c
  have set := Physical.blockRun os c (by simp [os,Named.Op.lower])
  have ce := evalBlock_frame (ops := os) (m := c) (d := ({48,186,198} : Finset ℕ)) (by
    simp [os,table,addr,output,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have he := CVP.keep_input hc ce (by decide) (by decide)
  have ac : SameOutside prepRegs a c := (ab.mono (by decide)).trans (bc.mono (by decide))
  have dc : c 161=(d : ℤ) := hc.matrix.columns
  have tc : c 171=((zp+d+2*m : ℕ) : ℤ) := (bc _ (by decide)).trans trialPtr
  have capC : c 187=((2^d : ℕ) : ℤ) := capacity
  have l : Walk.Arrangement B V p s tp vp zp (zp+d+2*m) :=
    ⟨layout.above,layout.basis,layout.point,layout.facets,by omega⟩
  refine ⟨_,buf.seq (pow.seq (set.seq (Physical.skip _))),ac.trans (ce.mono (by decide)),
    ⟨he,l,le_rfl,(ce _ (by decide)).trans ((bc _ (by decide)).trans z),(ce _ (by decide)).trans tc,
      ?_,(ce _ (by decide)).trans capacity⟩,(ce _ (by decide)).trans ((bc _ (by decide)).trans x),?_⟩ <;>
    simp [e,os,table,trial,rank,slots,addr,one,output,firstSlot,valuesBase,evalBlock,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,dc,tc,capC,hc.literals.2.1] <;> ring

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Enum
