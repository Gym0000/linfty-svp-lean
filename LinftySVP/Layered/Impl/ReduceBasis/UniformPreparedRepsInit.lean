import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLayerPrepareV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPower
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInFrom

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option maxRecDepth 12000

def repsInitParts := [powerTwo rank Layer.capacity,Layer.prepare,Slots.clear]

/-- Boot, height and dense table clear for the genuine representative
invocation. The canonical target and both caller ledgers survive. -/
theorem repsInitRun {m r p s vp tb T X : ℕ} (B : Mat m (r+1)) (V : List (Coeff r)) (ops pk : ℕ)
    (hm : m≤T) (pitch : s≤T) (basis : p≤T) (facets : vp≤T) (count : V.length≤T)
    (gram : Gram.limit (Layer.scratch tb m (r+1) (2^(r+1))) m (r+1)≤T)
    (aw : T.size≤X) (cw : prepareWords B+addressBits T≤X)
    (w : Window) (top : T≤w.hi) (wx : X≤(w.env 0).width) (a : Memory)
    (h : Layer.Base B V p s vp tb a) (ptr : a arena.val=(tb:ℤ)) (targetA : a target.val=0) (cash : Ledger a ops pk) :
    let n := 2^(r+1)
    ∃ u k, Steps w (seqs repsInitParts) a u k ∧ k≤(5+5*(r+1))+(prepareSteps B+(5+9*n)) ∧
      Layer.Frame B V p s vp tb n u ∧ Slots.At (Array.replicate n none : Table (r+1)) tb u ∧ u Height.fuel.val=(layerFuel B:ℤ) ∧
      u target.val=0 ∧ Ledger u ops pk := by
  intro n
  let d := r+1
  let cp := Layer.scratch tb m d n
  have hi := h.data.tableHigh
  have gT : Gram.limit cp m d≤T := gram
  have cpT : cp≤T := (by dsimp [Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG]; omega : cp≤Gram.limit cp m d).trans gT
  have room : tb+n*(d+1)+d+2*m≤T := cpT
  have nT : n≤T := (Nat.le_mul_of_pos_right n (by omega : 0<d+1)).trans (by omega)
  have bankCap : 257≤T := by omega
  obtain ⟨b,l,pow,fee,ab,capacity⟩ := powerTwoIn rank Layer.capacity d T X (by decide) (by decide) bankCap (by omega) nT aw w
    ⟨top,wx⟩ a ⟨h.mat.columns,h.literals⟩
  have hb : Layer.Base B V p s vp tb b := ⟨h.data.keep (H:=∅) (ab.mono Finset.subset_union_left) (by decide) (by simp),
    h.mat.keepBank ab (by decide) (by decide),(ab _ (by decide)).trans h.facets,(ab _ (by decide)).trans h.count,
    local_literals (ab.mono (by decide : ({52,Layer.capacity.val,ctl}:Finset ℕ)⊆locals 208)) h.literals⟩
  have tw : bits (b target.val)≤T.size := by rw [((ab _ (by decide)).trans targetA)]; exact Nat.zero_le _
  obtain ⟨c,j,prep,jf,bc,frame,fuel,targetC⟩ := prepareIn B V hm pitch basis facets count gram w ⟨top,cw.trans wx⟩ b
    ⟨hb,(ab _ (by decide)).trans ptr,capacity,tw⟩
  let P (v : Memory) := Layer.Frame B V p s vp tb n v
  have clearWindow := UniformVEnumIn.clearRuns tb d n T X hi bankCap (by omega) aw P (fun _ h => h.table)
    (fun _ h => h.base.mat.columns) (fun _ h => h.slots) (fun _ h => h.base.literals)
  obtain ⟨u,k,clear⟩ := clearWindow w top wx c frame
  obtain ⟨u',ref,cu,empty⟩ := Slots.clear_path tb d n c hi frame.table frame.base.mat.columns frame.slots frame.base.literals
  obtain rfl : u=u' := ref.memory clear
  have cost := ScanCharge.clear_count tb d n c hi ⟨frame.table,frame.base.mat.columns,frame.slots,frame.base.literals.1,frame.base.literals.2.1⟩
  rw [Executed.of_steps clear] at cost
  have tags := Slots.tag_sub tb d n
  have hu := frame.keep cu (by decide) (fun _ hit => (Finset.mem_Ico.mp (tags hit)).1) (by decide)
  have cpHigh : 257<cp := by dsimp [cp,Layer.scratch]; omega
  have preR (i : R) (free : i.val∉Layer.prepareRegs) := bc i.val (Finset.notMem_union.mpr ⟨free,fun hit => by
    have low := (Finset.mem_Ico.mp hit).1; change cp ≤ i.val at low; have := i.isLt; omega⟩)
  have kept (i : R) (free : i.val∉Slots.clearRegs) := cu i.val (Finset.notMem_union.mpr ⟨free,fun hit => by
    have low := (Finset.mem_Ico.mp (tags hit)).1; have := i.isLt; omega⟩)
  refine ⟨_,_,pow.seq (prep.seq (clear.seq (Steps.skip _ _))),?_,hu,empty,(kept Height.fuel (by decide)).trans fuel,
    (kept target (by decide)).trans targetC,?_,?_⟩
  · change l≤5+5*d at fee
    change j≤prepareSteps B at jf
    change l+(j+(k+0))≤(5+5*d)+(prepareSteps B+(5+9*n)); omega
  · exact (kept ledger (by decide)).trans ((preR ledger (by decide)).trans ((ab _ (by decide)).trans cash.1))
  · exact (kept peak (by decide)).trans ((preR peak (by decide)).trans ((ab _ (by decide)).trans cash.2))

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
