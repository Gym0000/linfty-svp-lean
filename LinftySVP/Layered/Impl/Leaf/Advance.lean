import LinftySVP.Layered.Impl.Leaf.AdvanceInvoke

/-! Append the checked occurrence, retain prior occurrences and restore the
parent break on each of the four leaf iteration exits. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Advance

open Algorithm Structured Model Kit Workspace LoopState
open private wordsV_length from LinftySVP.Layered.Main.Interface
open private Restore.reclaim from LinftySVP.Layered.Impl.Leaf.Restore

variable {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n}

private theorem keep_ready {x : View a w d c} {m u : Memory}
    (h : StartFull.Ready x m)
    (reg : ∀ i ∈ liveRegs, i ≠ 4 → i ≠ 9 → u i = m i)
    (data : ∀ i ∈ packetCells x ∪ inverseCells x, u i = m i) : StartFull.Ready x u := by
  have bank (i : ℕ) (hi : i ∈ Control.bankABI) : u i = m i := by
    exact reg i (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hi)))
      (by intro e; subst i; exact (by decide : 4 ∉ Control.bankABI) hi)
      (by intro e; subst i; exact (by decide : 9 ∉ Control.bankABI) hi)
  have packet := Control.keep_packet h.packet bank (fun i lo hi =>
    data i (Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨lo,hi⟩)))
  have matrix (i j : Fin a.n) :
      ReduceBasis.Rational.Pair u ((GeometryLayout.matrixRow x.geom.inverse i).atIndex j.val)
        (rationalInverse d.gamma.basis i j) := by
    have both := GeometryLayout.row_cell (p := x.geom.inverse) i j
    exact ⟨(data _ (Finset.mem_union_right _ both.1)).trans (h.inverse i j).num,
      (data _ (Finset.mem_union_right _ both.2)).trans (h.inverse i j).den⟩
  have geom (i : ℕ) (hi : i ∈ GeometryLayout.paramsCells) : u i = m i :=
    reg i (Finset.mem_union_right _ hi)
      (by intro e; subst i; exact (by decide : 4 ∉ GeometryLayout.paramsCells) hi)
      (by intro e; subst i; exact (by decide : 9 ∉ GeometryLayout.paramsCells) hi)
  have coin (i : ℕ) (hi : i ∈ SamplerCache.cells) : u i = m i :=
    reg i (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hi)))
      (by intro e; subst i; exact (by decide : 4 ∉ SamplerCache.cells) hi)
      (by intro e; subst i; exact (by decide : 9 ∉ SamplerCache.cells) hi)
  exact ⟨packet,⟨(geom 27 (by decide)).trans h.geometry.dim,(geom 178 (by decide)).trans h.geometry.two,
    (geom 179 (by decide)).trans h.geometry.stride,(geom 180 (by decide)).trans h.geometry.proposal,
    (geom 181 (by decide)).trans h.geometry.coeff,(geom 182 (by decide)).trans h.geometry.inverse,
    (geom 183 (by decide)).trans h.geometry.basis,(geom 184 (by decide)).trans h.geometry.center⟩,
    matrix,h.cache.keep coin,(reg 207 (by decide) (by decide) (by decide)).trans h.child,
    (reg 208 (by decide) (by decide) (by decide)).trans h.cap,
    (reg 209 (by decide) (by decide) (by decide)).trans h.retained⟩

private theorem below_writes (dst : ℕ) (ans : Next.Outcome) (i : ℕ) (pos : 257 < i) (low : i < dst) :
    i ∉ PreciseNext.writes dst ans := by
  cases ans with
  | error e => simp [PreciseNext.writes,PreciseNext.registers]; omega
  | ok out =>
    cases out with
    | none => simp [PreciseNext.writes,PreciseNext.registers]; omega
    | some xs => simp [PreciseNext.writes,PreciseNext.appendWrites,PreciseNext.registers,Finset.mem_Ico]; omega

private theorem write_scope {x : View a w d c} {j : ℕ} {xs : List (Vec a.n)} {m : Memory}
    {ans : Next.Outcome} (h : Returned x j xs ans m) :
    PreciseNext.writes (x.dest xs.length) ans ⊆ footprint w := by
  have sub : PreciseNext.registers ⊆ footprint w :=
    (by decide : PreciseNext.registers ⊆ Finset.range 258).trans Finset.subset_union_left
  cases ans with
  | error e => exact sub
  | ok out =>
    cases out with
    | none => exact sub
    | some p =>
      have dst := h.pending p rfl
      intro i hi
      rcases Finset.mem_union.mp hi with own | cells
      · exact sub own
      · have low := dst.destLow
        have top := dst.destHigh
        have bounds := Finset.mem_Ico.mp cells
        exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)

private theorem restore_state (x : View a w d c) {j : ℕ} {xs : List (Vec a.n)}
    {m : Memory} {ans : Next.Outcome} (h : Returned x j xs ans m)
    (positive : 0 < j) (fits : j ≤ Lcap a.n) :
    ∃ u, Steps w next m u (Next.cost ans+5) ∧ SameOutside (footprint w) m u ∧
      StartFull.Ready x u ∧ u 4 = Next.resultRemaining j ans ∧ u 9 = Next.resultLen xs.length ans ∧
      u 5 = Next.resultTag ans ∧
      Copy.Stored u x.retained (LoopState.words xs) ∧
      ∀ p, ans = .ok (some p) → Copy.Stored u (x.dest xs.length) p := by
  let D := x.dest xs.length
  let init := m.update 257 x.spill
  have top := x.child_room
  have lo := w.above
  have room : 257 < w.hi := by have := x.child.above; omega
  have dx := x.retained_low
  have dlo : 257 < D := by unfold D View.dest; omega
  have out := h.ready.ready
  have nonDyn (r : ℕ) (low : r ≤ 257) (free : r ∉ PreciseNext.registers) :
      r ∉ PreciseNext.writes D ans := by
    cases ans with
    | error _ => exact free
    | ok y =>
      cases y
      · exact free
      · simp [PreciseNext.writes,PreciseNext.appendWrites,free,Finset.mem_Ico,show ¬D ≤ r by omega]
  have cnt : m 4 = j := (keepReg (by decide)).symm.trans h.ready.counter
  have len : m 9 = xs.length := (keepReg (by decide)).symm.trans h.ready.count
  obtain ⟨v,run,frame,counter,count,tag,append⟩ := PreciseNext.path ans room positive cnt len h.tag
    ((cast_bits_le fits).trans (cap_fit_word x)) ((cast_bits_le h.ready.cap).trans (cap_fit_word x))
    (word_tag x ans) h.pending
  have baseV := (frame 0 (nonDyn 0 (by decide) (by decide))).trans ((keepReg (by decide)).symm.trans out.packet.base)
  have brkV := (frame 1 (nonDyn 1 (by decide) (by decide))).trans ((keepReg (by decide)).symm.trans out.packet.brkReg)
  have before : ∀ i, 257 < i → i < D → v i = init i := by
    intro i hi lt
    exact (frame i (below_writes D ans i hi lt)).trans (keepReg (by omega)).symm
  have head := (before w.ptr w.above (by unfold D View.dest; omega)).trans out.packet.head
  obtain ⟨fix,keep,sp⟩ := Restore.break_path out.packet.room baseV brkV head
  let u := evalBlock Restore.reclaim v
  have stable (i : ℕ) (hz : 257 < i) : u i = v i := keep i (by simp [Restore.breakWrites]; omega)
  have good (i : ℕ) (hi : i ∈ liveRegs) (h4 : i ≠ 4) (h9 : i ≠ 9) : u i = init i := by
    by_cases br : i = 257
    · subst i
      simpa [init,View.spill] using sp
    have bank : i < 258 := Finset.mem_range.mp ((by decide : liveRegs ⊆ Finset.range 258) hi)
    have free : Disjoint (((liveRegs.erase 4).erase 9).erase 257)
        (PreciseNext.registers ∪ Restore.breakWrites) := by decide
    have rm : i ∈ ((liveRegs.erase 4).erase 9).erase 257 := by simp [br,h4,h9,hi]
    have no : i ∉ PreciseNext.registers ∪ Restore.breakWrites := fun t => Finset.disjoint_left.mp free rm t
    exact (keep i (fun p => no (Finset.mem_union_right _ p))).trans
      ((frame i (nonDyn i (by omega) (fun p => no (Finset.mem_union_left _ p)))).trans (keepReg br).symm)
  have stored : ∀ i ∈ packetCells x ∪ inverseCells x, u i = init i := by
    intro i hi
    have pr := x.proposal_def
    have inv := x.geom.inverseEnd
    have pp := x.geom.proposalEnd
    have less : i < D := by
      simp [packetCells,inverseCells,VectorScan.cells,Finset.mem_Ico] at hi
      unfold D View.dest View.retained
      omega
    have high : 257 < i := by
      have low := x.geom.basisLow
      have cd := x.geom.basisEnd
      have pe := x.geom.centerEnd
      simp [packetCells,inverseCells,VectorScan.cells,Finset.mem_Ico] at hi
      omega
    exact (stable i high).trans (before i high less)
  have post := keep_ready out good stored
  have keep' : Restore.breakWrites ⊆ footprint w :=
    (by decide : Restore.breakWrites ⊆ Finset.range 258).trans Finset.subset_union_left
  refine ⟨u,run.seq fix,(frame.mono (write_scope h)).trans (keep.mono keep'),post,
    (keep 4 (by decide)).trans counter,(keep 9 (by decide)).trans count,(keep 5 (by decide)).trans tag,?_,?_⟩
  · intro i hi
    have low : x.retained+i < D := by unfold D View.dest; rw [← words_count xs]; omega
    exact (stable _ (by omega)).trans ((before _ (by omega) low).trans (h.ready.stored i hi))
  · intro p hp i hi
    have high : 257 < D+i := by unfold D View.dest; omega
    exact (stable _ high).trans ((append p hp).1 i hi)

private theorem state_effect {x : View a w d c} {j : ℕ} {xs : List (Vec a.n)} {u : Memory}
    (old : xs.length ≤ Lcap a.n) (ready : StartFull.Ready x u)
    (ans : Answer (Option (Vec a.n))) (counter : u 4 = Next.resultRemaining j (wireChoice xs ans))
    (count : u 9 = Next.resultLen xs.length (wireChoice xs ans))
    (tag : u 5 = Next.resultTag (wireChoice xs ans))
    (data : Copy.Stored u x.retained (LoopState.words xs))
    (append : ∀ p, wireChoice xs ans = .ok (some p) → Copy.Stored u (x.dest xs.length) p) :
    let ret := result xs ans
    Live x (remaining j ret) (retained xs ret) u ∧ u 5 = leafTag ret := by
  dsimp only
  cases ans with
  | error e => exact ⟨⟨ready,counter,count,old,data⟩,tag⟩
  | ok o =>
    cases o with
    | none => exact ⟨⟨ready,counter,count,old,data⟩,tag⟩
    | some p =>
      by_cases fit : xs.length < Lcap a.n
      · have p' := append (wordsV p) (by simp [wireChoice,fit])
        have eq : x.dest xs.length = x.retained+(xs.flatMap wordsV).length := by
          unfold View.dest; rw [← words_count xs]; rfl
        have above := w.above
        have vp := x.retained_low
        have stored := Next.retained_append (by omega : 257 < x.retained) data (eq ▸ p') (by intros; rfl)
        simp only [wireChoice,fit,ite_true,Next.resultRemaining,Next.resultLen,Next.resultTag] at counter count tag
        simp only [result,applyDecision,guardList,fit,ite_true,Except.map,remaining,retained,leafTag]
        exact ⟨⟨ready,counter,by simpa using count,(by (simp; omega)),stored⟩,tag⟩
      · simp only [wireChoice,fit,ite_false,Next.resultRemaining,Next.resultLen,Next.resultTag] at counter count tag
        simp only [result,applyDecision,guardList,fit,ite_false,Except.map,remaining,retained,leafTag]
        exact ⟨⟨ready,counter,count,old,data⟩,tag⟩

theorem path (s : Image) (inst : KnownLimit.Installed s) (x : View a w d c) {j : ℕ}
    {xs : List (Vec a.n)} {m : Memory} (input : Stage.Ready x j xs m)
    (cnt : j ≤ Lcap a.n) (positive : 0 < j) (ans : Answer (Option (Vec a.n)))
    (sig : Selection.result x.geom.proposal ans m)
    (width : ∀ y, ans = .ok (some y) → ∀ v ∈ wordsV y, bits v ≤ (w.env 0).width) :
    ∃ u k, Steps w (bodyTail s) m u k ∧ k ≤ bound a.n ∧ SameOutside (footprint w) m u ∧
      Live x (remaining j (result xs ans)) (retained xs (result xs ans)) u ∧
      u 5 = leafTag (result xs ans) := by
  obtain ⟨v,i,branch,ib,vf,after⟩ := invoke_path s inst x input cnt ans sig width
  obtain ⟨u,finish,uf,state,counter,count,tag,buf,app⟩ := restore_state x after positive cnt
  have fee : Next.cost (wireChoice xs ans) ≤ 27+16*a.n := by
    cases ans with
    | error _ => simp [wireChoice,Next.cost] <;> omega
    | ok o =>
      cases o with
      | none => simp [wireChoice,Next.cost] <;> omega
      | some y =>
        by_cases fit : xs.length < Lcap a.n <;> simp [wireChoice,fit,Next.cost,wordsV_length] <;> omega
  refine ⟨u,i+(Next.cost (wireChoice xs ans)+5),branch.seq finish,?_,vf.trans uf,?_⟩
  · unfold bound
    omega
  · exact state_effect input.live.cap state ans counter count tag buf app

end LinftySVP.Layered.Main.Impl.Leaf.Advance
