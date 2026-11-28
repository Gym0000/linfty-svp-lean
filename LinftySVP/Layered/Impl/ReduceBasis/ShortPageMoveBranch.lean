import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSingleInvoke

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke SlideMove SlideVisitV2

private theorem branchInvokeP {m d n hist} (win : Window) (o : Oracle) (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (l : Layout m d n hist) (B : Mat m d)
    (U : Change d) (i : ℕ) (dual : Bool) (space : l.work+96<win.hi) (mw : m<win.hi) (nw : n<win.hi)
    (bill : (C5.moveAt o B U i n dual).localOps.size ≤ (win.env 0).width)
    (peak : (C5.moveAt o B U i n dual).peak.size ≤ (win.env 0).width)
    (child : let A := C5.block (C5.applyChange B U) i n
      Top.PFrag win (chosenCode s.code dual) (SlideSingle.region l.child (chosenTop hi l dual)) (SlidePrimal.entry l.child A)
      (SlideSingle.returned l.child (subRun o A dual)) (chosenFee o l A dual)) :
    let A := C5.block (C5.applyChange B U) i n
    Top.PFrag win (SlideCalls.invoke (chosenCode s.code dual) bindings) (areaBranch hi l dual)
      (fun u => SlideMemory.Known (before l B U i dual) u ∧ SlideDurable.Packed u hist l.desc l.data)
      (chosen o l B U i dual) (73+chosenFee o l A dual+63) := by
  intro A
  let r := subRun o A dual
  let w := widthArg B (C5.applyChange B U) A U
  rw [SlideMove.model] at bill peak
  have bw : (arithmeticFee w+r.localOps).size ≤ (win.env 0).width :=
    (Nat.size_le_size (Nat.le_add_right _ _)).trans bill
  have pw : (max w r.peak).size ≤ (win.env 0).width :=
    (Nat.size_le_size (le_max_left _ _)).trans peak
  have call := singleCallP win l.child A r (chosenCode s.code dual) l.fp 0 7 19 20 (arithmeticFee w) w (chosenTop hi l dual)
    (chosenFee o l A dual) SlideShort.low (by move_layout l) (by change l.fp+96 ≤ l.work; move_layout l)
    (by change l.zp+n+2*(m*n) ≤ l.fp; move_layout l)
    ⟨by change 257<l.vp; move_layout l,Or.inr (by change l.fp+96 ≤ l.vp; move_layout l)⟩
    (by decide) (by decide) (by decide) (by decide) (oneRecord o A dual).1 (oneRecord o A dual).2 space mw nw
    ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ bw pw child
  apply keepWindow call (fun _ h => h)
  · intro u h
    refine ⟨Journal.read (j := Journal.entry (before l B U i dual)) (fun _ hit => known_of_mem h.1 hit) ?_,h.2⟩
    slide_read_sources
  · intro u v h fr out
    refine ⟨Journal.read (Journal.record (j := Journal.entry (before l B U i dual)) (fun _ hit => known_of_mem h.1 hit) fr out.1) ?_,out.2⟩
    slide_read_sources
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals (try simp only [areaBranch] at *); move_call_bounds l

theorem moveBranchP {m d n hist} (win : Window) (o : Oracle) (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (l : Layout m d n hist) (B : Mat m d)
    (U : Change d) (i : ℕ) (dual : Bool) (vst : Visit s hi (SlideHistory.selected B U i n dual))
    (space : l.work+96<win.hi) (mw : m<win.hi) (nw : n<win.hi)
    (bill : (C5.moveAt o B U i n dual).localOps.size ≤ (win.env 0).width)
    (peak : (C5.moveAt o B U i n dual).peak.size ≤ (win.env 0).width)
    (child : let A := C5.block (C5.applyChange B U) i n
      Top.PFrag win (chosenCode s.code dual) (SlideSingle.region l.child (chosenTop hi l dual)) (SlidePrimal.entry l.child A)
      (SlideSingle.returned l.child (subRun o A dual)) (chosenFee o l A dual)) :
    let A := C5.block (C5.applyChange B U) i n
    Top.PFrag win (seqs (branches s.code)) (areaBranch hi l dual)
      (fun u => SlideMemory.Known (before l B U i dual) u ∧ SlideDurable.Packed u hist l.desc l.data)
      (chosen o l B U i dual) (3+(3+(73+chosenFee o l A dual+63)+0)) := by
  intro A
  let E := areaBranch hi l dual
  let C (u : Memory) := SlideMemory.Known (before l B U i dual) u ∧ SlideDurable.Packed u hist l.desc l.data
  let P (u : Memory) := C u ∧ u 140=(dual.toNat : ℤ)
  have get : Top.PFrag win (SlideWorkspace.get 8 140) E C P 3 := by
    apply keepWindow (Top.loadP win l.fp 8 dual.toNat 140 (by move_layout l) (by move_layout l) (by (cases dual <;> dsimp <;> move_layout l)))
    · intro j hj; dsimp only [E]; (try simp only [areaBranch] at *); move_call_bounds l
    · intro u h; apply Journal.read (j := Journal.entry (before l B U i dual)) (fun _ hit => known_of_mem h.1 hit)
      slide_read_sources
    · intro u v h fr out
      refine ⟨⟨transport ?_ fr h.1,SlideDurable.keep fr ?_ h.2⟩,(scalar_holds ..).mp out.1⟩
      · simp only [SlideMove.before,SlideMove.fixed,SlideMove.permanent,SlideMove.offsets,Low.regs,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
        repeat' apply And.intro
        all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
        all_goals (try simp only [areaBranch] at *); move_call_bounds l
      · intro j hj; simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico] at hj; (try simp only [areaBranch] at *); move_call_bounds l
  apply recoverPaid (SlideVisitV2.chooseV2 o s l B U i dual vst)
  intro u hu
  obtain ⟨v,h,load,_,_,ready,flag⟩ := get u hu
  obtain ⟨z,j,st,_,_,_⟩ := (branchInvokeP win o s (hi := hi) l B U i dual space mw nw bill peak child) v ready
  have room : 256<win.hi := by move_layout l
  cases dual with
  | false =>
    have bw : bits (v (140:R).val) ≤ (win.env 0).width := by change bits (v 140) ≤ _; rw [flag]; exact Nat.zero_le _
    have br := Steps.ifFalse (a := SlideCalls.invoke (dualMoveText s.code) bindings) (by (change ¬0<v 140; rw [flag]; decide)) room bw st
    exact ⟨_,h+((1+j+2)+0),load.seq (br.seq (Steps.skip _ _))⟩
  | true =>
    have bw : bits (v (140:R).val) ≤ (win.env 0).width := by change bits (v 140) ≤ _; rw [flag]; exact Top.bitsBelow (by omega : 1<win.hi)
    have br := Steps.ifTrue (b := SlideCalls.invoke (SlidePrimalV2.text s.code) bindings) (by (change 0<v 140; rw [flag]; decide)) room bw st
    exact ⟨_,h+((1+j)+0),load.seq (br.seq (Steps.skip _ _))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
