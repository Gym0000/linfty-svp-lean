import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourAsk

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke SlidePrimal SlidePrimalV2

theorem primalInstallCallP {m d old} (w : Window) (o : Oracle) (s : SlideOracleV2.Interface o) (B : Mat m d) (l : Layout m d old)
    (space : l.cp+96<w.hi) (mw : m<w.hi) (dw : d<w.hi)
    (bill : (C5.primal o B).localOps.size ≤ (w.env 0).width) (peak : (C5.primal o B).peak.size ≤ (w.env 0).width)
    (inside : InstallWindow.Safety w SlideProgram.install (Known (SlidePlacedInstall.inputs l.child (childArgs o B)
      (l.rp+5) (l.zp+d+2*(m*d)) (old.length+1)))) :
    Top.PFrag w (SlideCalls.invoke SlideProgram.install request) (writeArea s l B)
      (fun u => SlideMemory.Known (afterAsk o B l) u ∧ SlideDurable.Packed u (old++[SlideHistory.record o B]) l.desc l.data)
      (SlidePrimal.result o B l) (79+installationFee o B l+63) := by
  let z := (o B).out
  let a := childArgs o B
  let r := C5.install B z
  let q := C5.query o B
  let hist := old++[SlideHistory.record o B]
  let rp := l.rp+5
  let dp := l.zp+d+2*(m*d)
  let cnt := old.length+1
  let y : Report := ⟨r.localOps,r.peak,rp,dp,cnt,0⟩
  let D := SlidePlacedInstall.area l.child
  let P (u : Memory) := SlideMemory.Known [basis l.bp B,coeff l.zp z,field l.fp 17 0] u ∧ SlideDurable.Packed u hist l.desc l.data
  let Q (u : Memory) := SlideMemory.Known [change l.dst r.out,field l.fp 17 0] u ∧ SlideDurable.Packed u hist l.desc l.data
  have dw : SlidePort.wordsUsed hist=SlidePort.wordsUsed old+d+2*(m*d) := by
    rw [SlideDurable.used_append]; simp [SlidePort.wordsUsed,SlideHistory.record,Nat.mul_assoc,Nat.add_assoc]
  have len : hist.length=old.length+1 := by simp [hist]
  have hold {u v : Memory} (fr : SameOutside (prepArea l.cp) u v) (h : P u) : P v := by
    refine ⟨transport ?_ fr h.1,SlideDurable.keep fr ?_ h.2⟩
    · simp only [safe_cons,safe_nil,and_true]; primal_v2_safe l
    · intro i hi; simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico,len,dw] at hi; primal_v2_bounds l
  have safe : Safe D (savedCaller l.fp l.cp q.localOps q.peak SlideShort.low) := by
    simp only [savedCaller,savedWords,Low.fields,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
    dsimp only [D]; primal_v2_safe l
  have keepQ {u v : Memory} (fr : SameOutside (resumeArea l.fp) u v) (h : Q u) : Q v := by
    refine ⟨transport ?_ fr h.1,SlideDurable.keep fr ?_ h.2⟩
    · simp only [safe_cons,safe_nil,and_true]; primal_v2_safe l
    · intro i hi; simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico,len,dw] at hi; primal_v2_bounds l
  let src := [reg 3 l.cp,field l.cp 11 (l.cp+96),field l.cp 0 m,field l.cp 1 d,field l.cp 2 l.bp,
    field l.cp 4 l.zp,field l.cp 10 l.dst,field l.cp 14 rp,field l.cp 15 dp,field l.cp 16 cnt]
  have callee : Top.PFrag w SlideProgram.install D (fun u => SlideMemory.Known (passed l.cp (wires l)) u ∧ P u)
      (fun v => SlideMemory.Known (childExit l.cp y) v ∧ Q v) (installationFee o B l) := by
    apply keepWindow (recoverPaid ((SlideBudget.paid_iff (SlidePlacedInstall.run l.child a rp dp cnt) _).mpr le_rfl) inside) (fun _ h => h)
    · intro u h
      have hs : SlideMemory.Known (src++[basis l.bp B,coeff l.zp z,field l.fp 17 0]) u := (known_append _ _ _).mpr ⟨h.1,h.2.1⟩
      apply Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem hs hit)
      change Journal.Reads _ [reg 3 l.cp,field l.cp 0 m,field l.cp 1 d,field l.cp 2 l.bp,field l.cp 4 l.zp,
        field l.cp 10 l.dst,field l.cp 11 (l.cp+96),field l.cp 14 rp,field l.cp 15 dp,field l.cp 16 cnt,basis l.bp B,coeff l.zp z]
      slide_read_sources
    · intro u v h fr out
      let J := Journal.entry [basis l.bp B,coeff l.zp z,field l.fp 17 0]
      have written := Journal.record (j := J) (fun _ hit => known_of_mem h.2.1 hit) fr out
      refine ⟨Journal.read written (by slide_read_sources),Journal.read written ?_,SlideDurable.keep fr ?_ h.2.2⟩
      · slide_read_sources; all_goals apply (park_scalar ..).mpr <;> primal_v2_bounds l
      · intro i hi; simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico,len,dw] at hi; primal_v2_bounds l
  have rwds : ReportFits w q.localOps q.peak y := by
    refine ⟨?_,?_,?_,?_,?_,Nat.zero_le _⟩
    · simpa only [C5.primal,Bind.bind,q,r,y,z,show (C5.query o B).out=(o B).out from (SlideOracle.query_fields o B).1] using bill
    · simpa only [C5.primal,Bind.bind,q,r,y,z,show (C5.query o B).out=(o B).out from (SlideOracle.query_fields o B).1] using peak
    · apply Top.abBelow (x := l.rp+5); primal_layout l
    · apply Top.abBelow (x := l.zp+d+2*(m*d)); primal_layout l
    · apply Top.abBelow (x := old.length+1); primal_layout l
  have go := tourTransactionP w _ request (wires l) false l.fp l.cp q.localOps q.peak SlideShort.low y D _ P Q
    (by primal_layout l) le_rfl space rfl (by
      intro u hu; simp only [wires,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num)
    (by change ([0,1,2,4,10,14,15,16] : List ℕ).Nodup; decide) (by
      intro a ha; simp only [wires,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> primal_layout l)
    (⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩) rwds hold safe keepQ callee
  apply keepWindow go Finset.subset_union_right
  · intro u h
    have initial : SlideMemory.Known ([reg 3 l.fp,field l.fp 11 l.cp]++SlideShort.low.regs++
        [field l.fp 0 m,field l.fp 1 d,field l.fp 2 l.bp,field l.fp 18 l.zp,field l.fp 10 l.dst,
          field l.fp 14 rp,field l.fp 15 dp,field l.fp 16 cnt,field l.fp 12 q.localOps,field l.fp 13 q.peak]) u := by
      have src := h.1
      simp only [afterAsk,SlideAsk.returned,Nat.zero_add,Nat.zero_max] at src
      apply Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem src hit)
      slide_read_sources
    refine ⟨initial,?_,h.2⟩
    apply Journal.read (j := Journal.entry (afterAsk o B l)) (fun _ hit => known_of_mem h.1 hit)
    slide_read_sources
  · intro u v h fr out
    have words : SlideMemory.Known [reg 3 l.fp,field l.fp 12 (q.localOps+r.localOps),field l.fp 13 (max q.peak r.peak),
        field l.fp 14 rp,field l.fp 15 dp,field l.fp 16 cnt,field l.fp 17 0,change l.dst r.out] v := by
      apply Journal.read (j := Journal.entry _) (fun _ hit => known_of_mem ((known_append _ _ v).mpr ⟨out.1,out.2.1⟩) hit)
      slide_read_sources
    have model : C5.primal o B=⟨r.out,q.localOps+r.localOps,[SlideHistory.record o B],max q.peak r.peak⟩ := by
      simp only [C5.primal,Bind.bind,C5.query,SlideHistory.install_calls,r,q,z,List.append_nil,SlideHistory.record]
    unfold SlidePrimal.result
    rw [model]
    exact ⟨words,out.2.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
