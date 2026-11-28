import LinftySVP.Layered.Impl.ReduceBasis.SlideDualVisitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke SlideMove

def operand {m n} (A : Mat m n) (dual : Bool) := if dual then reverseDual A else A

def chosenCode (t : Text) (dual : Bool) := if dual then dualMoveText t else SlidePrimalV2.text t
def chosenTop {m d n hist} (hi : ℕ → ℕ) (l : Layout m d n hist) (dual : Bool) :=
  if dual then dualTop hi l.child else primalTop hi l.child

noncomputable def chosenFee {m d n hist} (o : Oracle) (l : Layout m d n hist) (A : Mat m n) (dual : Bool) :=
  childFee o l A dual + SlideOracleV2.extra (operand A dual)

private theorem childRunV2 {m d n hist} (o : Oracle) (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ}
    (l : Layout m d n hist) (A : Mat m n) (dualFlag : Bool) (vst : Visit s hi (operand A dualFlag)) :
    Paid (chosenCode s.code dualFlag) (SlideSingle.region l.child (chosenTop hi l dualFlag)) (SlidePrimal.entry l.child A)
      (SlideSingle.returned l.child (subRun o A dualFlag)) (chosenFee o l A dualFlag) := by
  cases dualFlag
  · exact primal o s A l.child vst
  · exact dual o s A l.child vst

def branch (t : Text) : Text := .ifPos 140 (SlideCalls.invoke (dualMoveText t) bindings)
  (SlideCalls.invoke (SlidePrimalV2.text t) bindings)
def branches (t : Text) := [SlideWorkspace.get 8 140,branch t]

def areaBranch {m d n hist} (hi : ℕ → ℕ) (l : Layout m d n hist) (dual : Bool) :=
  prepArea l.work ∪ SlideSingle.region l.child (chosenTop hi l dual) ∪ resumeArea l.fp

private theorem invokeChildV2 {m d n hist} (o : Oracle) (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (l : Layout m d n hist) (B : Mat m d)
    (U : Change d) (i : ℕ) (dual : Bool) (vst : Visit s hi (SlideHistory.selected B U i n dual)) :
    let A := C5.block (C5.applyChange B U) i n
    Paid (SlideCalls.invoke (chosenCode s.code dual) bindings) (areaBranch hi l dual)
      (fun u => SlideMemory.Known (before l B U i dual) u ∧ SlideDurable.Packed u hist l.desc l.data)
      (chosen o l B U i dual) (73+chosenFee o l A dual+63) := by
  intro A
  let r := subRun o A dual
  let w := widthArg B (C5.applyChange B U) A U
  have call := SlideSingle.invoke l.child A r (chosenCode s.code dual) l.fp 0 7 19 20 (arithmeticFee w) w (chosenTop hi l dual)
    (chosenFee o l A dual) SlideShort.low (by move_layout l) (by change l.fp+96 ≤ l.work; move_layout l)
    (by change l.zp+n+2*(m*n) ≤ l.fp; move_layout l)
    ⟨by change 257<l.vp; move_layout l,Or.inr (by change l.fp+96 ≤ l.vp; move_layout l)⟩
    (by decide) (by decide) (by decide) (by decide) (oneRecord o A dual).1 (oneRecord o A dual).2 (childRunV2 o s l A dual vst)
  apply SlideInstall.keepPaid call (fun _ h => h)
  · intro u h
    refine ⟨Journal.read (j := Journal.entry (before l B U i dual)) (fun _ hit => known_of_mem h.1 hit) ?_,h.2⟩
    slide_read_sources
  · intro u v h fr out
    have read := Journal.record (j := Journal.entry (before l B U i dual)) (fun _ hit => known_of_mem h.1 hit) fr out.1
    refine ⟨Journal.read read ?_,out.2⟩
    slide_read_sources
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals (try simp only [areaBranch] at *); move_call_bounds l

theorem chooseV2 {m d n hist} (o : Oracle) (s : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (l : Layout m d n hist) (B : Mat m d)
    (U : Change d) (i : ℕ) (dual : Bool) (vst : Visit s hi (SlideHistory.selected B U i n dual)) :
    let A := C5.block (C5.applyChange B U) i n
    Paid (seqs (branches s.code)) (areaBranch hi l dual)
      (fun u => SlideMemory.Known (before l B U i dual) u ∧ SlideDurable.Packed u hist l.desc l.data)
      (chosen o l B U i dual) (3+(3+(73+chosenFee o l A dual+63)+0)) := by
  intro A
  let E := areaBranch hi l dual
  let C (u : Memory) := SlideMemory.Known (before l B U i dual) u ∧ SlideDurable.Packed u hist l.desc l.data
  let P (u : Memory) := C u ∧ u 140=(dual.toNat : ℤ)
  let Q := chosen o l B U i dual
  have get : Paid (SlideWorkspace.get 8 140) E C P 3 := by
    apply SlideInstall.keepPaid (SlideStraightCost.paid (loadField l.fp 8 dual.toNat 140 (by move_layout l))
      (show SlideStraightCost.price (SlideWorkspace.get 8 140)=some 3 from rfl))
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
  have raw := invokeChildV2 o s l B U i dual vst
  have reset {u : Memory} (h : Q u) : Q (u.update ctl 1) := by
    obtain ⟨words,log⟩ := h
    let fr := (SameOutside.refl ({ctl} : Finset ℕ) u).update (Finset.mem_singleton_self ctl) (1 : ℤ)
    refine ⟨transport ?_ fr words,SlideDurable.keep fr ?_ log⟩
    · simp only [SlideMove.after,SlideMove.fixed,SlideMove.permanent,SlideMove.offsets,List.cons_append,List.nil_append,safe_cons,safe_nil,and_true]
      repeat' apply And.intro
      all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
      all_goals simp only [Finset.mem_singleton,show ctl=256 from rfl]; move_layout l
    · intro j hj; simp only [SlideDurable.words,Finset.mem_union,Finset.mem_Ico] at hj
      simp only [Finset.mem_singleton,show ctl=256 from rfl]; move_layout l
  have branch : Paid (branch s.code) E P Q (3+(73+chosenFee o l A dual+63)) := by
    cases dual with
    | false =>
      apply Paid.no (r := 140) (x := 0) (by decide) (fun _ h => h.2) (by change (256:ℕ)∈areaBranch hi l false; (try simp only [areaBranch] at *); move_call_bounds l) (fun _ h => reset h)
      exact raw.widen (fun _ h => h.1) (fun _ => id) le_rfl
    | true =>
      have on := Paid.yes (r := 140) (b := SlideCalls.invoke (SlidePrimalV2.text s.code) bindings) (x := 1)
        (by decide) (fun _ (h : P _) => h.2) (raw.widen (fun _ (h : P _) => h.1) (fun _ => id) le_rfl)
      exact on.widen (fun _ h => h) (fun _ h => h) (by dsimp only [A]; omega)
  exact get.seq (branch.seq (SlideStraightCost.paid (SlideSwitch.skip _ _) rfl))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideVisitV2
