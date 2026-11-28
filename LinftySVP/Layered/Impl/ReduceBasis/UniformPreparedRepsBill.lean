import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedControllers
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerRepresentatives

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit C5 ArrayKernel MV
open MV.Layer (capacity outerWidth remaining index)

def repsBillParts : List Text := [block [.add aux capacity capacity,.add aux aux aux,.add ledger ledger aux,mov widthArg outerWidth],
  charge,block [mov remaining Height.fuel,.const index 0]]

private def billFields (n W fuel ops pk : ℕ) : List (ℕ × ℤ) :=
  [(44,0),(45,1),(46,2),(206,W),(207,n),(216,ops),(217,pk),(230,fuel)]

noncomputable def repsBillBudget (n W fuel ops pk : ℕ) : Budget :=
  (scalarTrace (seqs repsBillParts) (registerImage (billFields n W fuel ops pk))).2

theorem repsBillRun {m r B V p s vp tb n e} (he : @Layer.Frame m r B V p s vp tb n e)
    (fuel : e Height.fuel.val=(layerFuel B:ℤ)) (targetE : e target.val=0) (empty : Slots.At (Array.replicate n none : Table (r+1)) tb e)
    (ops pk : ℕ) (cash : Ledger e ops pk) (win : Window) (room : 257≤win.hi)
    (wx : (repsBillBudget n (width B) (layerFuel B) ops pk).width≤(win.env 0).width) :
    ∃ k j, Steps win (seqs repsBillParts) e k j ∧ j≤(repsBillBudget n (width B) (layerFuel B) ops pk).steps ∧
      Layer.Frame B V p s vp tb n k ∧ Slots.At (Array.replicate n none : Table (r+1)) tb k ∧ k index.val=0 ∧
      k remaining.val=(layerFuel B:ℤ) ∧ k target.val=0 ∧ Ledger k (ops+4*n+arithmeticFee (width B)) (max pk (width B)) := by
  let args := billFields n (width B) (layerFuel B) ops pk
  have chk : (UniformVEnum.Scalar.check (seqs repsBillParts) (registerKeys args)).isSome=true := by
    rw [show registerKeys args={44,45,46,206,207,216,217,230} from rfl]; decide
  obtain ⟨U,matchU⟩ := Option.isSome_iff_exists.mp chk
  have pins : ∀ a∈args,e a.1=a.2 := by
    simp only [args,billFields,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨he.base.literals.1, he.base.literals.2.1, he.base.literals.2.2, he.width, he.cap, cash.1, cash.2, fuel⟩
  obtain ⟨b,j,run,fee,_⟩ := scalarIn (seqs repsBillParts) (registerImage args) matchU win
    ⟨(scalar_top _ _ matchU).trans room,wx⟩ e (agreeImage args pins)
  have oldOps : e 216=(ops:ℤ) := cash.1
  let os : Ops := [.add aux capacity capacity,.add aux aux aux,.add ledger ledger aux,mov widthArg outerWidth]
  let f := evalBlock os e
  have init := Physical.blockRun os e (by simp [os,mov,Named.Op.lower])
  have ef := evalBlock_frame (ops := os) (m := e) (d := ({49,154,216} : Finset ℕ)) (by simp [os,mov,aux,widthArg,ledger,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have cap : e 207=(n : ℤ) := he.cap
  have wB : e 206=(width B : ℤ) := he.width
  have cost : Ledger f (ops+4*n) pk := by
    refine ⟨?_,(ef _ (by decide)).trans (cash.2)⟩
    simp [f,os,mov,zero,aux,capacity,ledger,widthArg,outerWidth,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,oldOps,cap]; ring
  have val : f widthArg.val=(width B : ℤ) := by
    simp [f,os,mov,zero,aux,capacity,ledger,widthArg,outerWidth,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,wB,he.base.literals.1]
  obtain ⟨g,bill,fg,paid⟩ := charge_path f _ _ _ val cost (local_literals (ef.mono (by decide : ({49,154,216} : Finset ℕ)⊆locals 217)) he.base.literals)
  let setOps : Ops := [mov remaining Height.fuel,.const index 0]
  let k := evalBlock setOps g
  have set := Physical.blockRun setOps g (by simp [setOps,mov,Named.Op.lower])
  have gk := evalBlock_frame (ops := setOps) (m := g) (d := ({209,210} : Finset ℕ)) (by simp [setOps,mov,index,remaining,writesIn,Named.Op.lower,bank,Op.writeAddress])
  let R := ({49,154,216} : Finset ℕ)∪billWrites∪{209,210}
  have ek : SameOutside R e k := ((ef.mono (by decide)).trans (fg.mono (by decide))).trans (gk.mono (by decide))
  have fuelG : g 230=(C5.layerFuel B : ℤ) := (fg _ (by decide)).trans ((ef _ (by decide)).trans fuel)
  have zg := (fg 44 (by decide)).trans ((ef 44 (by decide)).trans he.base.literals.1)
  have start : k index.val=0 ∧ k remaining.val=(C5.layerFuel B : ℤ) := by
    simp [k,setOps,index,remaining,Height.fuel,mov,zero,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,fuelG,zg]
  have hk := he.keep (H := ∅) (ek.mono Finset.subset_union_left) (by decide) (by simp) (by decide)
  have semantic : Physical (seqs repsBillParts) e k := init.seq (bill.seq (set.seq (Physical.skip _)))
  have eq := semantic.memory run
  subst b
  refine ⟨k,j,run,fee,hk,empty.keep ek (by decide),start.1,start.2,(ek 165 (by decide)).trans targetE,paid.keep gk (by decide) (by decide)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
