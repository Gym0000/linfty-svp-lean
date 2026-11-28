import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueControls
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShellBounds

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open private Restoring rawReg restore_first restore_one from LinftySVP.Layered.Impl.ReduceBasis.MVExactRestoreV2
open private receive_regroup from LinftySVP.Layered.Impl.ReduceBasis.MVExactReceiveV3

private theorem restoreIn (w : Window) (p : ℕ) (s : Fin 7 → ℤ) (hp : 257<p) (room : p+7<w.hi)
    (width : ∀ i, bits (s i) ≤ (w.env 0).width) :
    ExecutesIn w (code (seqs ConditionBank.restoreParts))
      (fun u => u 14=((p+7:ℕ):ℤ) ∧ ParkedControls p s u) := by
  have first := gluePost (restore_first p hp s) (w := w) (by
    intro u h
    let os : Ops := [.const 150 7,.sub 151 14 150,.load 14 151]
    refine ⟨_,_,Steps.block os ?_⟩
    simp (disch := omega) [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,(h.1),(by simpa using h.2 0),show p≠151 by omega,show p≠150 by omega,width]
    window_close)
  have one (i : Fin 6) := gluePost (restore_one p hp s i) (w := w) (by
    intro u h
    let j : Fin 7 := ⟨i.val+1,by omega⟩
    have data : u (p+(i.val+1))=s j := h.2.1 j
    let os : Ops := [.const 155 (i.val+1:ℕ),.add 155 151 155,.load (ConditionBank.slot (rawReg i)) 155]
    have address : ((p:ℤ)+((i.val:ℤ)+1)).toNat=p+(i.val+1) := by omega
    have avoid : p+(i.val+1)≠155 := by omega
    refine ⟨_,_,Steps.block os ?_⟩
    simp (disch := omega) [os,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,(h.1),data,address,avoid,width]
    window_close)
  have last : WindowRun w .skip (Restoring p s 7) (fun _ => True) :=
    fun u _ => ⟨u,0,Steps.skip w u,trivial⟩
  have run := first.seq ((one 0).seq ((one 1).seq ((one 2).seq ((one 3).seq ((one 4).seq ((one 5).seq last))))))
  exact InstallWindow.Runs.safety (run)

set_option hygiene false in local macro "adv₂ " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· glue_read_fields); (· decide)))
private theorem receiveHeadIn (w : Window) (p ops pk ans n : ℕ) (hp : 257<p) (room : p+16<w.hi)
    (wo : ops.size ≤ (w.env 0).width) (wp : pk.size ≤ (w.env 0).width) (oa : ans<w.hi) (na : n<w.hi) :
    Top.PRule w (code (seqs receiveHeadParts)) receiveHeadWrites
      [reg 14 p,field p 12 ops,field p 13 pk,field p 10 ans,field p 16 n]
      [reg 216 ops,reg 217 pk,reg 230 ans,reg 232 n] 12 := by
  change Top.PRule w (seqs [readParent 12 216,readParent 13 217,readParent 10 230,readParent 16 232]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(3+(3+0)))) ?_ (by decide)
  adv₂ (read_parent_in w p 12 ops 216 hp (by omega) wo)
  adv₂ (read_parent_in w p 13 pk 217 hp (by omega) wp)
  adv₂ (read_parent_in w p 10 ans 230 hp (by omega) (Top.bitsBelow oa))
  adv₂ (read_parent_in w p 16 n 232 hp (by omega) (Top.bitsBelow na))
  exact Top.finishP (by glue_read_fields)

local macro "receive_fields" : tactic => `(tactic|
  (unfold parentReturnFields; slide_read_sources
   all_goals apply (park_scalar ..).mpr <;> simp [collectWrites,show ctl=256 from rfl] <;> omega))
local macro "receive_area" : tactic => `(tactic|
  (intro i h; simp [receiveWrites,collectWrites] at *; omega))

set_option hygiene false in local macro "adv " t:term : tactic =>
  `(tactic| (apply Top.advanceP $t; (· receive_fields); (· receive_area)))
private theorem afterIn (w : Window) (fp old pk ops peak ans n dir work : ℕ) (hf : 257<fp)
    (room : fp+96≤w.hi) (ansB : ans<w.hi) (nB : n<w.hi) (dirB : dir<w.hi) (workB : work<w.hi)
    (bill : (old+ops).size ≤ (w.env 0).width) (wide : (max pk peak).size ≤ (w.env 0).width) :
    Top.PRule w (code (seqs receiveAfterParts)) (receiveWrites fp)
      ([reg 14 fp,reg 216 ops,reg 217 peak,reg 230 ans,reg 232 n]++parentReturnFields fp old pk dir work) [] 33 := by
  change Top.PRule w (seqs [writeParent 21 230,writeParent 75 232,code (SlideWorkspace.collect 12 13),
    code (SlideWorkspace.move 76 65),code (SlideWorkspace.move 11 67)]) _ _ _ _
  apply Top.beginP
  refine Top.PFrag.fee (f := 3+(3+(15+(6+(6+0))))) ?_ (by decide)
  adv (write_parent_in w fp 21 ans 230 (by decide) hf (by omega) (Top.bitsBelow ansB))
  adv (write_parent_in w fp 75 n 232 (by decide) hf (by omega) (Top.bitsBelow nB))
  adv (glueCollect w fp old pk ops peak hf (by omega) bill wide)
  adv (glueMove w fp 76 65 dir hf (by omega) (by omega) (Top.abBelow dirB))
  adv (glueMove w fp 11 67 work hf (by omega) (by omega) (Top.abBelow workB))
  exact Top.finishP (by slide_read_sources)

/-- The receiver reads the child's own return fields before restoring the parent and collecting the ledger. -/
theorem shell_large_receive {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {j : ℕ} (hj : j<d) (large : 4≤d-j) (w : Window) (fit : (reserveStar.budget p B).fits w) :
    let fp := p+2*m*d
    let cur := visitWork p B j
    let D := visitDual B j
    ExecutesIn w (code ConditionProgram.receiveChild)
      (largeReturnInput D fp cur (visitOldOps B j) (visitOldPeak B j) (visitSaved fp)) := by
  intro fp cur D
  let r := d-j
  let child := cur+7
  let s := shortVia (@basicMV) D (half r)
  let dst := SlidePort.outputBase child m r
  let dir := SlidePort.descBase child m r
  let work := SlidePort.scratchBase child (Mapped.shortArgs D) .shortVia
  let old := visitOldOps B j
  let pk := visitOldPeak B j
  have hc : 257<cur := visit_work_high p B hp hj.le
  have room := visit_frame_room p B hp ad hj
  have stop := reserve_chunk_stop p B ad hp hj
  have info := (visitChunk_room D (visitNode p B j) cur (visit_work_fresh p B j)).2
  have no : ¬ d-j<4 := by omega
  simp only [visitChunk,childRun,no,ite_false] at stop info
  let slice := reserveSlice m d (width B)
  have st : work ≤ cur+2*slice := stop
  have calls : dir+5*s.calls.length ≤ work := info
  have cap : cur+9*slice ≤ w.hi := (reserve_visit_work_room p B ad hp hj).trans fit.1
  have lower : child+96 ≤ dst := by dsimp [dst,SlidePort.outputBase,SlidePort.coeffBase,SlidePort.changeBase,SlidePort.basisBase,SlideCalls.frameWords]; omega
  have order : dst ≤ dir := Nat.le_add_right ..
  obtain ⟨work₁,peak₁⟩ := shell_arm_ledger_words ad hj fit (show childRun D=s from ite_eq_right no)
  have wo := (Nat.size_le_size (Nat.le_add_left s.localOps old)).trans work₁
  have wp := (Nat.size_le_size (le_max_right pk s.peak)).trans peak₁
  have ws (i : Fin 7) : bits (visitSaved fp i)≤(w.env 0).width := by
    by_cases zero : i=0
    · simpa [visitSaved,zero] using (Top.bitsBelow (w := w) (show fp<w.hi by omega))
    · simp only [visitSaved,zero,ite_false]; exact Nat.zero_le _
  intro u h
  have ret := receive_restore_uniform cur s.localOps s.peak dst s.calls.length (visitSaved fp) hc
  have front := Kern2.paidP ret (w := w) (fun v pre => by
    have f := pre.1
    obtain ⟨a,i,st,_,fr,_⟩ := receiveHeadIn w child s.localOps s.peak dst s.calls.length (by omega)
      (by omega) wo wp (by omega) (by omega) v ⟨(scalar_holds ..).mpr f.ptr,(scalar_holds ..).mpr f.ops,(scalar_holds ..).mpr f.peak,
        (scalar_holds ..).mpr f.answer,(scalar_holds ..).mpr f.count,trivial⟩
    have saved : ParkedControls cur (visitSaved fp) a := fun t =>
      (fr _ (by simp [receiveHeadWrites]; omega)).trans (pre.2 t)
    obtain ⟨b,k,last⟩ := restoreIn w cur _ hc (by omega) ws a ⟨((fr _ (by decide)).trans f.ptr),saved⟩
    exact ⟨b,i+k,st.seq last⟩)
  obtain ⟨a,i,st,_,fr,back,received⟩ := front u ⟨(h.1.1),h.2.1⟩
  have kept := transport (D := receiveHeadWrites ∪ restoreWrites) (xs := parentReturnFields fp old pk dir work)
    (by simp only [parentReturnFields,safe_cons,safe_nil,and_true,field,park_scalar]
        simp [receiveHeadWrites,restoreWrites]; omega) fr h.2.2
  have par : a 14=(fp:ℤ) := (back 0).trans (by simp [visitSaved])
  obtain ⟨x,k,last,_⟩ := afterIn w fp old pk s.localOps s.peak dst s.calls.length dir work (by (dsimp [fp]; omega)) (by omega)
    (by omega) (by omega) (by omega) (by omega) work₁ peak₁ a
    ((known_append ..).mpr ⟨⟨(scalar_holds ..).mpr par,(scalar_holds ..).mpr received.1,(scalar_holds ..).mpr received.2.1,
      (scalar_holds ..).mpr received.2.2.1,(scalar_holds ..).mpr received.2.2.2,trivial⟩,kept⟩)
  exact ⟨x,i+k,Grid.Link.steps receive_regroup (st.seq last)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
