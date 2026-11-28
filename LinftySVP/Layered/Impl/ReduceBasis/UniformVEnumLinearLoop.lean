import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumLinearNeighbors

/-! Each table extraction is checked at its current remaining fuel. At fuel
zero the physical while guard exits immediately, so its invariant needs
only the guard width. The model provides the two ledger bounds whenever
there is another extraction. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open private UniformVEnum.visit UniformVEnum.enumStepU from LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumLoop
open private UniformVEnumIn.foundIndex' from LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInLoop
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

private def Live {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (X E F : ℕ)
    (x : UniformVEnum.EnumState d) : Prop :=
  let r := C5.enumerateLoop B V t x.fuel x.table
  TableW x.table E ∧ r.peak ≤ E ∧ x.ops + r.localOps ≤ F ∧ (max x.pk r.peak).size ≤ X

private theorem nextFuel {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (x : UniformVEnum.EnumState d) :
    (UniformVEnum.enumNext B t V x).fuel ≤ x.fuel-1 := by
  cases e : (C5.popIndex B t x.table).out with
  | none => simp [UniformVEnum.enumNext,e]
  | some y => obtain ⟨j,q,z⟩ := y; simp [UniformVEnum.enumNext,e]

private theorem nextLive {m d X E F} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (x : UniformVEnum.EnumState d)
    (h : Live B t V X E F x) (on : 0 < (UniformVEnum.enumNext B t V x).fuel) :
    Live B t V X E F (UniformVEnum.enumNext B t V x) := by
  rcases x with ⟨k,A,ops,pk⟩
  cases k with
  | zero => have ne := nextFuel B t V ⟨0,A,ops,pk⟩; change _ ≤ 0 at ne; omega
  | succ k =>
    obtain ⟨tw,pe,tot,pw⟩ := h
    cases ev : (C5.popIndex B t A).out with
    | none => simp [UniformVEnum.enumNext,ev] at on
    | some y =>
      obtain ⟨i,q,z⟩ := y
      simp [UniformVEnum.enumNext,ev] at on
      have eq := Enum.more_model B V t k A i q z ev
      simp only at eq
      change (C5.enumerateLoop B V t (k+1) A).peak ≤ E at pe
      change ops+(C5.enumerateLoop B V t (k+1) A).localOps ≤ F at tot
      change (max pk (C5.enumerateLoop B V t (k+1) A).peak).size ≤ X at pw
      rw [eq] at pe tot pw
      simp only at pe tot pw
      simp only [Live,UniformVEnum.enumNext,ev,Nat.add_one_sub_one,Walk.lastFee,
        ite_eq_right (Nat.ne_of_gt on),Nat.add_zero]
      refine ⟨(relaxes_tableW B t z q V _ E (tw.set i false (tw z (popped_mem ev)))).mono
        (max_le le_rfl (show (Enum.around B V t A i q z).peak ≤ E by omega)),by omega,?_,?_⟩
      · simpa only [Nat.add_assoc] using tot
      · simpa only [max_assoc] using pw

private theorem visitRuns₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp dp tb n : ℕ)
    (A : Table d) (k ops pk T X E F : ℕ)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T) (powT : 2^d ≤ T) (tableT : tb+n*(d+1) ≤ T) (hp : 257<tb)
    (addrW : T.size ≤ X) (sW : m=0 ∨ d=0 ∨ s.size ≤ X) (lenW : V.length.size ≤ X)
    (wb : width B ≤ E) (wt : pwidth t ≤ E) (wv : ∀ v ∈ V, zwidth v ≤ E)
    (wide : arithmeticWords₂ m d E + T.size ≤ X) (FX : F.size ≤ X) (kw : (k+1).size ≤ X)
    (live : Live B t V X E F ⟨k+1,A,ops,pk⟩) :
    RunsW UniformVEnum.visit (UniformVEnum.LoopInput B t V p s tp vp zp dp tb n ⟨k+1,A,ops,pk⟩) T X := by
  rintro w hT hX a h
  let f := C5.popIndex B t A
  have capA := h.capacity
  have lay := h.frame.layout
  have ord := h.frame.ordered
  have space := cap.trans hT
  have cells : ∀ (row : Fin m) (col : Fin d), p+row.val*s+2*col.val+2 ≤ T :=
    fun row col => by have := lay.basis row col; have := lay.residual; omega
  have troom : tp=0 ∨ tp+2*m≤T := Or.inr (by have := lay.point; have := lay.residual; omega)
  obtain ⟨tw,pe,tot,pw⟩ := live
  change (C5.enumerateLoop B V t (k+1) A).peak ≤ E at pe
  change ops+(C5.enumerateLoop B V t (k+1) A).localOps ≤ F at tot
  change (max pk (C5.enumerateLoop B V t (k+1) A).peak).size ≤ X at pw
  have w0 : arithmeticWords₂ m d E ≤ X := by omega
  have numW := (enumOrigin_bound (m:=m) (d:=d) (E:=E) le_rfl).trans w0
  have entryW : ∀ z ∈ tableValues A, zwidth z ≤ 2*E ∧ UniformPrepared.coeffWords z ≤ X := fun z hz =>
    ⟨(tw z hz).trans (by omega),(enumArithmetic_bounds (m:=m) (d:=d) (tw z hz)).2.2.2.2.trans w0⟩
  have pre : ops+f.localOps ≤ F ∧ (max pk f.peak).size ≤ X := by
    cases ev : f.out with
    | none => rw [Enum.stopped_model B V t k A ev] at tot pw; exact ⟨tot,pw⟩
    | some y =>
      obtain ⟨i,q,z⟩ := y
      rw [Enum.more_model B V t k A i q z ev] at pe tot pw
      dsimp only [f] at *
      exact ⟨by omega,(Nat.size_le_size (by omega)).trans pw⟩
  obtain ⟨b,j,pop,ab,found,located,billed⟩ := popIndexW B t A p s tp tb ops pk T X (2*E) F cap mT dT
    cells troom addrW sW (wb.trans (by omega)) (wt.trans (by omega)) numW (capA ▸ tableT) hp entryW pre.1 FX pre.2
    w hT hX a ⟨⟨h.frame.prices,h.table,h.frame.tablePtr,capA ▸ h.frame.cap⟩,h.bill⟩
  cases ev : f.out with
  | none =>
    have off : b Pop.winner.val=0 := show Pop.Selected b (none : Pop.Best d) from ev ▸ found
    obtain ⟨c,l,set,_⟩ := constIn Enum.remaining 0 T X cap (Nat.zero_le _) (fun _ => True) w ⟨hT,hX⟩ b trivial
    have branch := Steps.ifFalse (r:=Pop.winner) (a:=Enum.extract) (off ▸ (by decide : ¬0<(0:ℤ))) space
      (off ▸ Nat.zero_le _) set
    exact ⟨_,_,pop.seq (branch.seq (Steps.skip _ _))⟩
  | some y =>
    obtain ⟨i,q,z⟩ := y
    let ix : Fin A.size := ⟨i,UniformVEnumIn.foundIndex' B t A ev⟩
    let near := Enum.around B V t A i q z
    rw [Enum.more_model B V t k A i q z ev] at tot pw pe
    simp only at pe pw tot
    have rOps : Walk.lastFee k ≤ (C5.enumerateLoop B V t k near.out).localOps := by
      cases k <;> simp [Walk.lastFee,C5.enumerateLoop,C5.paid]
    have count : ops+f.localOps+near.localOps+Walk.lastFee k ≤ F := by dsimp only [near,f] at *; omega
    have peakE : near.peak ≤ E := by dsimp only [near]; omega
    have billW : (max (max pk f.peak) near.peak).size ≤ X :=
      (Nat.size_le_size (by dsimp only [f,near]; omega)).trans pw
    have qW : Rational.Width q (scoreOperandLimit m d (2*E)) := by
      have good (j : Fin A.size) v (hit : A[j]=some (v,true)) :=
        score_width_le B t v (2*E) (wb.trans (by omega))
          ((tw v (mem_tableValues A j hit)).trans (by omega)) (wt.trans (by omega))
      apply scanned_best B t A 0 0 _ good A.size le_rfl i q z
      simpa [Pop.full,f] using ev
    have room : Slots.atIndex tb d i + 1 + d ≤ T := (slotIndex_bounds ix (capA ▸ tableT)).2.1
    have ptr := UniformVEnum.popped_at (ev ▸ found) (capA ▸ located)
    have ptrW := (Nat.size_le_size (by omega : Slots.atIndex tb d i + 1 ≤ T)).trans addrW
    have sub : Pop.writes ⊆ Enum.coreWrites d n zp dp tb :=
      (by decide : Pop.writes ⊆ Enum.coreRegs).trans Finset.subset_union_left
    obtain ⟨c,l,ex,_⟩ := extractW₂ B t V p s tp vp zp dp tb n A capA ix q z k (ops+f.localOps) (max pk f.peak)
      T X E F cap mT dT powT tableT addrW sW lenW kw wb wt (tw z (popped_mem ev)) wv tw qW peakE wide count FX billW
      w hT hX b ⟨⟨h.frame.keep (ab.mono sub),h.table.keep ab (by decide),ev ▸ found,capA ▸ located⟩,
        (ab _ (by decide)).trans h.fuel,billed⟩
    have branch := Steps.ifTrue (r:=Pop.winner) (b:=op (.const Enum.remaining 0))
      (ptr ▸ (by positivity : (0:ℤ)<((Slots.atIndex tb d i+1:ℕ):ℤ))) space (ptr ▸ ptrW.trans hX) ex
    exact ⟨_,_,pop.seq (branch.seq (Steps.skip _ _))⟩

theorem enumerateLoopW₂ {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp zp dp tb n : ℕ)
    (fuel : ℕ) (A : Table d) (ops pk T X E F : ℕ)
    (cap : 257 ≤ T) (mT : m ≤ T) (dT : d ≤ T) (powT : 2^d ≤ T) (tableT : tb+n*(d+1) ≤ T) (hp : 257<tb)
    (addrW : T.size ≤ X) (sW : m=0 ∨ d=0 ∨ s.size≤X) (lenW : V.length.size≤X) (fuelW : fuel.size≤X)
    (wb : width B≤E) (wt : pwidth t≤E) (wv : ∀ v∈V, zwidth v≤E)
    (tw : TableW A E) (pe : (C5.enumerateLoop B V t fuel A).peak≤E)
    (wide : arithmeticWords₂ m d E+T.size≤X)
    (tot : ops+(C5.enumerateLoop B V t fuel A).localOps≤F) (FX : F.size≤X)
    (pw : (max pk (C5.enumerateLoop B V t fuel A).peak).size≤X) :
    RunsW Enum.loop (UniformVEnum.LoopInput B t V p s tp vp zp dp tb n ⟨fuel,A,ops,pk⟩) T X := by
  let P := UniformVEnum.LoopInput B t V p s tp vp zp dp tb n
  let D := Enum.coreWrites d n zp dp tb
  let Good (x : UniformVEnum.EnumState d) := x.fuel.size ≤ X ∧ (0<x.fuel → Live B t V X E F x)
  let next (s : Subtype Good) : Subtype Good := ⟨UniformVEnum.enumNext B t V s.val, by
    have dec := nextFuel B t V s.val
    refine ⟨(Nat.size_le_size (dec.trans (Nat.sub_le ..))).trans s.property.1,fun on =>
      nextLive B t V s.val (s.property.2 (by omega)) on⟩⟩
  have ctlD : ctl∈D := Finset.mem_union_left _ (by decide : ctl∈Enum.coreRegs)
  have step (x : Subtype Good) (pos : 0<x.val.fuel) :
      FragW UniformVEnum.visit D (P x.val) (P (next x).val) T X := by
    rcases x with ⟨⟨k,A',o,b⟩,ok⟩
    cases k with
    | zero => exact (Nat.not_lt_zero _ pos).elim
    | succ k =>
      exact (visitRuns₂ B t V p s tp vp zp dp tb n A' k o b T X E F cap mT dT powT tableT hp
        addrW sW lenW wb wt wv wide FX ok.1 (ok.2 pos)).withFragment
        (UniformVEnum.enumStepU B t V p s tp vp zp dp tb n A' k o b)
  have reset (x : Subtype Good) (a : Memory) (h : P x.val a) : P x.val (a.update ctl 1) := by
    have fr := (SameOutside.refl {ctl} a).update (by simp : ctl∈({ctl}:Finset ℕ)) (1:ℤ)
    exact ⟨h.frame.keep (fr.mono (Finset.singleton_subset_iff.mpr ctlD)),h.capacity,h.table.keep fr (by decide),
      (fr _ (by decide)).trans h.fuel,h.bill.keep fr (by decide) (by decide)⟩
  let start : Subtype Good := ⟨⟨fuel,A,ops,pk⟩,fuelW,fun _ => ⟨tw,pe,tot,pw⟩⟩
  have lp := FragW.loop Enum.remaining UniformVEnum.visit D (fun x : Subtype Good => P x.val) (fun _ => True)
    (fun x => x.val.fuel) next ctlD cap (fun x => x.property.1) (fun _ _ h => h.fuel) reset
    (fun x on => (nextFuel B t V x.val).trans_lt (by omega)) step (fun _ _ _ _ => trivial) start
  rcases Nat.eq_zero_or_pos fuel with rfl|pos
  · intro w hT hX u h
    have off : u Enum.remaining.val=0 := h.fuel
    have rw := (Nat.size_le_size (by omega : ops ≤ F)).trans FX
    have addrOps : addressBits ops ≤ (w.env 0).width := rw.trans hX
    have oneW : bits (1:ℤ)≤(w.env 0).width := (word_le addrW hX (by omega : 1≤T))
    have hi := cap.trans hT
    have incSafe : safeOp w u ((inc ledger).lower bank 0) := by
      have bill := h.bill.1
      change u 216=(ops:ℤ) at bill
      simp [inc,ledger,MV.one,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
        bill,h.frame.input.literals.2.1,oneW,addrOps] <;> omega
    exact ⟨_,_,Steps.ifFalse (off ▸ (by decide : ¬0<(0:ℤ))) hi (off ▸ Nat.zero_le _) (Steps.atom _ (by simp [inc,Named.Op.lower]) incSafe)⟩
  · exact (FragW.yes (x:=(fuel:ℤ)) cap fuelW (by exact_mod_cast pos) (fun _ h => h.fuel) lp).runs

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnumIn
