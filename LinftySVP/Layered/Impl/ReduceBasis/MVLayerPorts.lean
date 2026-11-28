import LinftySVP.Layered.Impl.ReduceBasis.MVLayerDone
import LinftySVP.Layered.Impl.ReduceBasis.MVEnumBody
import LinftySVP.Layered.Impl.ReduceBasis.MVRank
import LinftySVP.Layered.Impl.ReduceBasis.MVMetricRows
import LinftySVP.Layered.Impl.ReduceBasis.MVLedgerPath
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerInsert

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
open Algorithm Structured Kit C5 ArrayKernel MVTrace
open ArrayAudit (Words facts)

def joinedAt (tb d n : ℕ) := tb+n*(d+1)
def pointAt (tb d n : ℕ) := joinedAt tb d n+d
def addressRegs : Finset ℕ := {48,208,211,212,213}
def addressPath (m d tb n : ℕ) (v : Memory) (base : v arena.val=(tb : ℤ)) (rows : v MV.rows.val=(m : ℤ))
    (dReg : v rank.val=(d : ℤ)) (num : v capacity.val=(n : ℤ)) (lit : Literals v) :
    ∃ a, Physical layout v a ∧ SameOutside addressRegs v a ∧ a parentTable.val=(tb : ℤ) ∧
      a joined.val=(joinedAt tb d n : ℤ) ∧ a point.val=(pointAt tb d n : ℤ) ∧ a childArena.val=(scratch tb m d n : ℤ) := by
  let os : Ops := [mov parentTable arena,.add addr rank one,.mul addr capacity addr,.add joined parentTable addr,
    .add point joined rank,.add addr MV.rows MV.rows,.add childArena point addr]
  have start := Physical.blockRun os v (by simp [os,mov,Named.Op.lower])
  have f := evalBlock_frame (ops := os) (m := v) (d := addressRegs) (by
    simp [os,addressRegs,mov,parentTable,joined,point,childArena,addr,writesIn,Named.Op.lower,bank,Op.writeAddress])
  change v 168=(tb : ℤ) at base
  change v 160=(m : ℤ) at rows
  change v 161=(d : ℤ) at dReg
  change v 207=(n : ℤ) at num
  refine ⟨_,start,f,?_,?_,?_,?_⟩ <;>
    simp [os,joinedAt,pointAt,scratch,parentTable,joined,point,childArena,addr,arena,capacity,rank,MV.rows,mov,one,zero,
      evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,base,rows,dReg,num,lit.1,lit.2.1] <;> ring

theorem done_calls {m r} (B : Mat m (r+1)) (A : Table (r+1)) (q : ℚ) : (C5.layerDone B A q).calls=[] := by
  have st (a : Run Bool) (e : Option (Coeff (r+1) × Bool)) (old : a.calls=[]) :
      (a >>= fun b => doneAction B q b e).calls=[] := by
    cases e with
    | none => simp [doneAction,Bind.bind,paid,old]
    | some x => obtain ⟨z,b⟩ := x; simp [doneAction,Bind.bind,C5.arithmetic,old]
  have fold (xs : List (Option (Coeff (r+1) × Bool))) (a : Run Bool) (old : a.calls=[]) :
      (xs.foldl (fun r e => r >>= fun b => doneAction B q b e) a).calls=[] := by
    induction xs generalizing a with
    | nil => exact old
    | cons x xs ih => exact ih _ (st a x old)
  have proof : (donePrefix B q A 0 0 A.size).calls=[] := fold _ _ rfl
  simpa only [done_model] using proof

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Layer
