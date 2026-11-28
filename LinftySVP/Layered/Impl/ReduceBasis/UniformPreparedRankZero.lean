import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedBitLength
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedControllers
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSpecKernel

/-! Rank zero does not enter representatives or the filter. The rank body
still copies the caller's real pointer and initializes the output headers. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option linter.unusedSimpArgs false

private theorem zeroPower {w : Window} (u : Memory) (cap : 257≤w.hi) (wide : 1≤(w.env 0).width)
    (lit : Literals u) (arg : u 240=0) :
    ∃ v, Steps w (powerTwo Rank.fullRank 248) u v 5 ∧ SameOutside {52,248,ctl} u v ∧ v 248=1 := by
  let os : Ops := [.const 248 1,mov 52 Rank.fullRank]
  have oneW : bits (1:ℤ) ≤ _ := wide
  have zeroW : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have safe : safeBlock w os u := by
    simp [os,mov,Rank.fullRank,zero,safeBlock,safeOp,Op.instruction,Named.Op.lower,bank,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,lit.1,arg,oneW,zeroW] <;> omega
  let a := evalBlock os u
  have off : a 52=0 := by simp [a,os,mov,zero,Rank.fullRank,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,arg,lit.1]
  have fr : SameOutside ({52,248,ctl}:Finset ℕ) u a := evalBlock_frame (by
    simp [os,mov,Rank.fullRank,writesIn,Op.writeAddress,Named.Op.lower,bank])
  exact ⟨_,(Steps.block os safe).seq ((Steps.whileDone (off ▸ (by decide : ¬0<(0:ℤ))) cap (off ▸ zeroW)).seq
    (Steps.skip _ _)),fr.update (by simp) 1,by
      simp [a,os,mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl=256 from rfl]⟩

theorem rankZeroRun {w : Window} (t : ℕ) (v : Memory) (cap : 257 ≤ w.hi) (wide : max 1 t.size ≤ (w.env 0).width)
    (col : v rank.val=0) (arenaP : v arena.val=(t:ℤ)) (lit : Literals v) (ledger0 : v ledger.val=0) :
    ∃ u, Steps w Rank.body v u 20 := by
  obtain ⟨oneW,ptrW⟩ := max_le_iff.mp wide
  have zW : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1:ℤ) ≤ (w.env 0).width := oneW
  let start : Ops := [mov Rank.fullRank rank,mov Rank.saved arena]
  change v 161=0 at col
  change v 168=_ at arenaP
  have first : safeBlock w start v := by
    simp [start,mov,Rank.fullRank,Rank.saved,rank,arena,zero,safeBlock,safeOp,Op.instruction,Named.Op.lower,bank,
      Op.eval,memoryAddresses,operands,Finsupp.update_apply,lit.1,col,arenaP,zW,show addressBits t ≤ _ from ptrW] <;> omega
  let a := evalBlock start v
  have va : SameOutside ({240,241}:Finset ℕ) v a := evalBlock_frame (by
    simp [start,mov,Rank.fullRank,Rank.saved,writesIn,Op.writeAddress,Named.Op.lower,bank])
  have startVals : a 240=0 ∧ a 241=(t:ℤ) := by
    simp [a,start,mov,Rank.fullRank,Rank.saved,rank,arena,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,col,arenaP,lit.1]
  have la := local_literals (va.mono (by decide : ({240,241}:Finset ℕ)⊆locals 242)) lit
  obtain ⟨b,pow,ab,val⟩ := zeroPower a cap oneW la startVals.1
  let os : Ops := [.mul aux 248 rank,.add aux aux aux,.add Rank.work Rank.saved aux,mov Rank.remaining rank,
    .const rank 0,mov facets Rank.saved,.const count 0,inc ledger]
  have rowB : b 161=0 := (ab _ (by decide)).trans ((va _ (by decide)).trans col)
  have oldB : b 241=(t:ℤ) := (ab _ (by decide)).trans startVals.2
  have leftB : b 216=0 := (ab _ (by decide)).trans ((va _ (by decide)).trans ledger0)
  have lb := local_literals (ab.mono (by decide : ({52,248,ctl}:Finset ℕ)⊆locals 249)) la
  have safe : safeBlock w os b := by
    simp [os,mov,inc,Rank.work,Rank.saved,Rank.remaining,rank,facets,count,ledger,aux,zero,one,safeBlock,safeOp,Op.instruction,
      Named.Op.lower,bank,Op.eval,memoryAddresses,operands,Finsupp.update_apply,rowB,oldB,leftB,lb.1,lb.2.1,val,zW,w1,
      show addressBits t ≤ _ from ptrW] <;> omega
  let c := evalBlock os b
  have vals : c 243=0 ∧ c 166=(t:ℤ) ∧ c 167=0 ∧ c 44=0 := by
    simp [c,os,mov,inc,Rank.work,Rank.saved,Rank.remaining,rank,facets,count,ledger,aux,zero,one,evalBlock,
      Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rowB,oldB,lb.1]
  let f := c.update ctl 1
  have stop : Steps w (.whilePos Rank.remaining Rank.next) c f 3 := Steps.whileDone
    (vals.1 ▸ (by decide : ¬0<(0:ℤ))) cap (vals.1 ▸ zW)
  let last : Ops := [mov Enum.output facets,mov Enum.length count]
  have fin : safeBlock w last f := by
    simp [f,last,mov,Enum.output,Enum.length,facets,count,zero,safeBlock,safeOp,Op.instruction,Named.Op.lower,bank,
      Op.eval,memoryAddresses,operands,Finsupp.update_apply,show ctl=256 from rfl,vals.2.1,vals.2.2.1,vals.2.2.2,zW,
      show addressBits t ≤ _ from ptrW] <;> omega
  exact ⟨_,(Steps.block start first).seq (pow.seq ((Steps.block os safe).seq (stop.seq ((Steps.block last fin).seq (Steps.skip _ _)))))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
