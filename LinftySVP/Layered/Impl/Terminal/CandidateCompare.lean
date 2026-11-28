import LinftySVP.Layered.Impl.Terminal.CandidateWindow

/-! The two norm scans and the integer-membership gate on arbitrary finite
input words, with the C2 owner's unchanged comparisons and scan bounds. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.CandidateRun
open Algorithm Structured Model Kit Candidate
open scoped Classical
open private Path UpdateRegs ReadWords Ratio Ratio.num Ratio.den Ratio.small Ratio.ofRat Ratio.value Ratio.positive
  Ratio.small_zero Ratio.test Ratio.test_pos Ratio.test_bound vectorRatio ctl_eq start_vector vector_coordinates Coordinates.keep
  word_vec_rat norm_scan scanScratch scanVector square_register expWord nonzeroProposal norm_of_vector
  updateWords update_room incumbentAt proposedAt setup_update keep_packet update_regs_keep read_update_old read_update_new
  save_ratio compare_winner comparisonCells assessmentCells assessUpdate updateSetupCells
  UpdateRegs.incumbent UpdateRegs.proposed UpdateRegs.zero from LinftySVP.Layered.Impl.Candidate

private theorem scan {T : ℕ} {a : Input} {w : Window} {m : Memory} (v : Vec a.n) {p : ℕ}
    (reg : Fin 256) (high : 24 < reg.val) (input : UpdateRegs a w m) (ptr : m reg.val = p)
    (lo : 257 ≤ p) (room : p+2*a.n ≤ w.hi)
    (read : ReadWords m p (wordsV v)) (hw : ∀ z ∈ wordsV v, bits z ≤ T)
    (bound : 4*T+1 ≤ (w.env 0).width) :
    Path w scanScratch (scanVector reg) m (16*a.n+8)
      (fun u => u 23 = Ratio.num (vectorRatio v) ∧ u 24 = Ratio.den (vectorRatio v) ∧
        Ratio.small T (vectorRatio v)) := by
  have ctlHi : ctl < w.hi := by rw [ctl_eq]; omega
  obtain ⟨u,k,start,hk,fu,st⟩ := start_vector reg high input ptr ctlHi (by omega) (by omega)
  let qs := List.ofFn v
  have eq : qs.length = a.n := List.length_ofFn
  have src := Coordinates.keep (vector_coordinates v read) fu (by intro i _; simp; omega)
  have words (x : ℚ) (hx : x ∈ qs) : Ratio.small T (Ratio.ofRat x) := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact word_vec_rat v hw j
  obtain ⟨z,j,scan,hj,fz,out⟩ := norm_scan qs _ (eq.symm ▸ st) lo ctlHi
    (by rw [eq]; intro i hi; omega) (by omega) (by rw [eq]; omega) src (Ratio.small_zero _) words bound
  rw [eq] at hj
  exact ⟨z,k+j,start.seq scan,by omega,(fu.mono (by decide)).trans (fz.mono (Finset.subset_insert ..)),out⟩

private theorem nonzero {T : ℕ} {a : Input} {w : Window} {m : Memory} (v : Vec a.n)
    (num : m 23 = Ratio.num (vectorRatio v)) (hi : 256 < w.hi)
    (vw : Ratio.small T (vectorRatio v)) (width : 4*T+1 ≤ (w.env 0).width) :
    Path w ({29}:Finset ℕ) (block nonzeroProposal) m 1
      (fun u => (0 < u 29 ↔ v ≠ 0) ∧ bits (u 29) ≤ (w.env 0).width) := by
  let r := vectorRatio v
  obtain ⟨u,k,run,hk,f,shape⟩ := square_register num hi (expWord vw.1 (by omega))
  have value : Ratio.value r = infNorm v := norm_of_vector v
  have positive : 0 < |((Ratio.num r):ℝ)| ↔ v ≠ 0 := by
    rw [← infNorm_pos_iff,← value]
    unfold Ratio.value
    rw [div_pos_iff_of_pos_right (by exact_mod_cast (Ratio.positive r))]
  have rW : ((Ratio.num r)*(Ratio.num r)).natAbs ≤ 2^(2*T) := by
    rw [Int.natAbs_mul, two_mul, pow_add]
    exact Nat.mul_le_mul vw.1 vw.1
  refine ⟨u,k,run,hk,f,?_,?_⟩
  · rw [shape]
    change 0 < (Ratio.num r)*(Ratio.num r) ↔ _
    rw [← positive, abs_pos, ← pow_two, sq_pos_iff]
    exact_mod_cast (Iff.rfl : (Ratio.num r) ≠ 0 ↔ (Ratio.num r) ≠ 0)
  · rw [shape]
    exact expWord rW (by omega)

theorem assessment {T : ℕ} {a : Input} {w : Window} {m : Memory} (b : Candidate a.B) (v : Vec a.n)
    (data : PacketData w (updateWords a b v) m) (one : m 4 = 1)
    (words : ∀ z ∈ updateWords a b v, bits z ≤ T) (word : 4*T+1 ≤ (w.env 0).width) :
    Path w assessmentCells assessUpdate m (32*a.n+38)
      (fun u => PacketData w (updateWords a b v) u ∧ UpdateRegs a w u ∧ u 40 = incumbentAt w a ∧
        (0 < u 28 ↔ infNorm v < infNorm b.val) ∧ bits (u 28) ≤ (w.env 0).width ∧
        (0 < u 29 ↔ v ≠ 0) ∧ bits (u 29) ≤ (w.env 0).width) := by
  let s := incumbentAt w a
  let p := proposedAt w a
  have full : p+2*a.n ≤ w.hi := update_room data
  have above := w.above
  have sp : 257 ≤ s := by unfold s incumbentAt; omega
  have pp : 257 ≤ p := by unfold p proposedAt; omega
  have so : s+2*a.n ≤ w.hi := by unfold p proposedAt at full; omega
  have cap : 256 < w.hi := by omega
  have firstW (z : ℤ) (hz : z ∈ wordsV b.val) : bits z ≤ T :=
    words _ (List.mem_append_left _ (List.mem_append_right _ hz))
  have secondW (z : ℤ) (hz : z ∈ wordsV v) : bits z ≤ T :=
    words _ (List.mem_append_right _ hz)
  obtain ⟨u,k,init,hk,fu,regs0,sel⟩ := setup_update data one
  have in0 := keep_packet data fu (by decide)
  obtain ⟨t,l,first,hl,ft,tn,td,ts⟩ := scan b.val 38 (by decide) regs0 (UpdateRegs.incumbent regs0)
    sp so (read_update_old in0) firstW word
  let score0 := vectorRatio b.val
  have keep0 := update_regs_keep regs0 ft (by decide)
  obtain ⟨u',j,save,hj,fs,storedN,storedD⟩ := save_ratio score0 tn td (UpdateRegs.zero keep0) cap ts word
  have live := update_regs_keep keep0 fs (by decide)
  have frames := (ft.mono (by decide : scanScratch ⊆ comparisonCells)).trans (fs.mono (by decide))
  obtain ⟨z,e,second,he,fz,zn,zd,zs⟩ := scan v 39 (by decide) live (UpdateRegs.proposed live) pp full
    (read_update_new (keep_packet in0 frames (by decide))) secondW word
  let score1 := vectorRatio v
  have regs1 := update_regs_keep live fz (by decide)
  obtain ⟨z',f,cmp,hf,fCmp,test⟩ := compare_winner ((fz 14 (by decide)).trans storedN)
    ((fz 15 (by decide)).trans storedD) zn zd (UpdateRegs.zero regs1) cap ts zs word
  obtain ⟨y,g,nonzero,hg,fy,pass,good⟩ := nonzero v ((fCmp 23 (by decide)).trans zn) cap zs word
  have later := (fz.mono (by decide : scanScratch ⊆ comparisonCells)).trans
    ((fCmp.mono (by decide : ({25,26,28,29}:Finset ℕ) ⊆ comparisonCells)).trans (fy.mono (by decide)))
  have total := (fu.mono (by decide : updateSetupCells ⊆ assessmentCells)).trans
    ((frames.trans later).mono (by decide : comparisonCells ⊆ assessmentCells))
  have stable := (frames.trans later) 40 (by decide)
  have result : y 28 = Ratio.test score0 score1 := (fy 28 (by decide)).trans test
  have latest := update_regs_keep (update_regs_keep regs1 fCmp (by decide)) fy (by decide)
  refine ⟨y,k+(l+(j+(e+(f+g)))),init.seq (first.seq (save.seq (second.seq (cmp.seq nonzero)))),by omega,
    total,keep_packet data total (by decide),latest,stable.trans sel,?_,?_,pass,good⟩
  · rw [result,Ratio.test_pos]
    exact Iff.of_eq (congrArg₂ (fun x y : ℝ => x<y) (norm_of_vector v) (norm_of_vector b.val))
  · rw [result]
    exact expWord (Ratio.test_bound ts zs) word

end LinftySVP.Layered.Main.Impl.Terminal.Termination.CandidateRun
