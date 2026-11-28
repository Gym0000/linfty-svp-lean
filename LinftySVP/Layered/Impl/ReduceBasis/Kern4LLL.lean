import LinftySVP.Layered.Impl.ReduceBasis.Kern4Start
import LinftySVP.Layered.Impl.ReduceBasis.Kern3Zero

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Kern3 Preprocessing FasterSVP.GDD26
open SlideMemory (reg basis change)

private theorem hitWordT {T X p m d : ℕ} (hp : 257<p) (A : Mat m d) (U : Change d) (n ops peak wb : ℕ) (i j : Fin d)
    (hit : badPair (reduceSuffix A 0)=some (i,j)) (hd : 0<d) (lim : LLL.limit p m d ≤ T) (hX : T.size ≤ X)
    (mT : m ≤ T) (counter : (n+1).size ≤ X)
    (wC : ∀ r c, Rational.Width (reduceSuffix A 0 r c) X) (wV : ∀ r c, Rational.Width (LLL.updated A U r c : ℚ) X) :
    let l := LLL.layout p m d hp (fun _ => none)
    let C := reduceSuffix A 0
    let V := LLL.updated A U
    let h := LLL.tagged (LLL.active p m d (n+1) ops peak wb) (LLLCache.tagValue C)
    TPath T X LLL.onHit (l.store h (LLL.reducedData A U).grid)
      (l.store (LLL.active p m d n ops peak wb) (LLL.initialData (LLL.swap C i j) (LLL.swap V i j)).grid) := by
  intro l C V h
  obtain ⟨hT,dT⟩ := limit_bounds hp lim
  let bg : Store := fun _ => none
  let a := LLL.reducedData A U
  obtain ⟨adj,val⟩ := LLL.adjacent hit
  have val' : LLLCache.tagValue C=j.val := val
  let h₁ := result LLL.hitOps h
  have ok : defined LLL.hitOps h := by
    simp [LLL.hitOps,defined,Arith.ready,Arith.update,Arith.dst,Arith.val,h,LLL.tagged,LLL.active,LLL.headers,
      SizePass.headers,Gram.headers]
  have bd : ArithBd X LLL.hitOps h := by
    simp [LLL.hitOps,ArithBd,Arith.update,Arith.dst,Arith.val,h,LLL.tagged,LLL.active,LLL.headers,
      SizePass.headers,Gram.headers,Function.update_apply,val']
    (repeat' apply And.intro) <;> first
      | exact_mod_cast bits_nat counter
      | exact ab_le (by omega) hX
      | exact bits_le (by omega) (by omega) hX
      | omega
  have prep := TPath.ofB (arithB l a.grid hT LLL.hitOps h ok bd)
  have hs : LLL.Shape p m d h₁ := by
    apply LLL.Shape.set _ 30 (by simp [LLL.ShapeSlot]) _
    apply LLL.Shape.set _ 16 (by simp [LLL.ShapeSlot]) _
    apply LLL.Shape.set _ 18 (by simp [LLL.ShapeSlot]) _
    apply LLL.Shape.set _ 61 (by simp [LLL.ShapeSlot]) _
    exact (LLL.activeShape p m d (n+1) ops peak wb).set 29 (by simp [LLL.ShapeSlot]) _
  have iv : h₁ 18=some (i.val : ℤ) := by
    simp [h₁,LLL.hitOps,result,Arith.update,Arith.dst,Arith.val,h,LLL.tagged,val',adj]
  have jv : h₁ 16=some (j.val : ℤ) := by
    simp [h₁,LLL.hitOps,result,Arith.update,Arith.dst,Arith.val,h,LLL.tagged,val',LLL.active,LLL.headers,
      SizePass.headers,Gram.headers]
  let b := {a with gram := {a.gram with basis := LLL.swap C i j}}
  have swapA : TPath T X LLL.swapCode (l.store h₁ a.grid) (l.store h₁ b.grid) := by
    rw [LLL.gramStore,LLL.gramStore]
    exact swapCodeT hp (LLL.shadow p hp bg a) hs a.gram i j iv jv ⟨rfl,rfl⟩ rfl hd lim hX mT wC
  have swapB := swapUT hp bg hs b V i j iv jv (fun _ _ => rfl) (fun _ _ => rfl) ⟨rfl,rfl⟩ hd lim hX wV
  exact recoverT (LLL.hitPath hp bg A U n ops peak wb i j hit) (prep.seq (swapA.seq swapB)) (Included.refl _)

private theorem loopWordT {T X p m d : ℕ} (hp : 257<p) (B : Mat m d) (parts : LLLParts T X p m d hp B)
    (hT : 257 ≤ T) (hX : T.size ≤ X) (dT : d ≤ T) (counter : (LLL.initialFuel B).size ≤ X) :
    ∀ (fuel : ℕ) (A : Mat m d) (U : Change d) (ops pk : ℕ), Visit B fuel A U ops pk →
    TPath T X LLL.loopCode
      ((LLL.layout p m d hp (fun _ => none)).store (LLL.active p m d fuel (ops+1) pk (C5.width B))
        (LLL.initialData A U).grid)
      ((LLL.layout p m d hp (fun _ => none)).store
        (LLL.active p m d 0 (LLL.tailLoop B fuel A U ops pk).localOps (LLL.tailLoop B fuel A U ops pk).peak (C5.width B))
        (LLL.onlyU (LLL.tailLoop B fuel A U ops pk).out)) := by
  let L := LLL.layout p m d hp (fun _ => none)
  intro fuel
  induction fuel with
  | zero =>
    intro A U ops pk _
    exact (TPath.done (r := Port.reg 30) (body := LLL.body) _ (L.publicStore _ _) 0 (by simp [LLL.active])
      (by decide) hT (bits_le (le_refl _) (by omega) hX)).weaken (LLL.returnU hp _ _ U (fun _ _ => rfl))
  | succ k ih =>
    intro A U ops pk v
    let wb := C5.width B
    let C := reduceSuffix A 0
    let V := LLL.updated A U
    let w := LLL.chargeWidth B A C V
    let paid := ops+arithmeticFee w
    let pk' := max pk w
    let r := LLL.reducedData A U
    let h := LLL.active p m d (k+1) (ops+1) pk wb
    let mid := LLL.tagged (LLL.active p m d (k+1) (paid+1) pk' wb) (LLLCache.tagValue C)
    have ready : TPath T X LLL.chargedIteration (L.store h (LLL.initialData A U).grid) (L.store mid r.grid) :=
      parts.pass k A U ops pk v
    have test : L.store mid r.grid (Port.reg 29).val=some (LLLCache.tagValue C : ℤ) := by simp [mid,LLL.tagged]
    have guard : L.store h (LLL.initialData A U).grid (Port.reg 30).val=some ((k+1 : ℕ) : ℤ) := by
      simp [h,LLL.active]
    have wtag : bits (LLLCache.tagValue C : ℤ) ≤ X := bits_le (by positivity) (by have := tag_le C; omega) hX
    have wk : bits ((k+1 : ℕ) : ℤ) ≤ X := bits_nat ((Nat.size_le_size v.fuel_le).trans counter)
    cases hit : badPair C with
    | none =>
      have tag : LLLCache.tagValue C=0 := by simp [LLLCache.tagValue,hit]
      let o := LLL.active p m d 0 paid pk' wb
      have result : LLL.tailLoop B (k+1) A U ops pk=⟨V,paid,[],pk'⟩ := by
        simp only [LLL.tailLoop,show badPair (reduceSuffix A 0)=none from hit] <;> rfl
      have no : TPath T X LLL.onStop (L.store mid r.grid) (L.store o (LLL.onlyU V)) := by
        dsimp only [mid]
        rw [tag]
        exact parts.stop k A U ops pk v hit
      have branch : TPath T X LLL.next (L.store mid r.grid) (L.store o (LLL.onlyU V)) :=
        TPath.cond (Port.reg 29) _ test (L.publicStore o (LLL.onlyU V) ctl (by simp [temps])) hT wtag
          (fun pos => False.elim (by rw [tag] at pos; omega)) (fun _ => no)
      have leave := TPath.done (T := T) (X := X) (r := Port.reg 30) (body := LLL.body) (L.store o (LLL.onlyU V))
        (L.publicStore _ _) 0 (by simp [o,LLL.active]) (by decide) hT (bits_le (le_refl _) (by omega) hX)
      have run := TPath.more ((k+1 : ℕ) : ℤ) guard (by positivity) (L.publicStore _ _) (ready.seq branch) leave hT wk
      rw [result]
      exact run
    | some pair =>
      obtain ⟨i,j⟩ := pair
      obtain ⟨adj,tag⟩ := LLL.adjacent hit
      let A' := LLL.swap C i j
      let U' := LLL.swap V i j
      have result : LLL.tailLoop B (k+1) A U ops pk=LLL.tailLoop B k A' U' paid pk' := by
        simp only [LLL.tailLoop,show badPair (reduceSuffix A 0)=some (i,j) from hit] <;> rfl
      have yes : TPath T X LLL.onHit (L.store mid r.grid)
          (L.store (LLL.active p m d k (paid+1) pk' wb) (LLL.initialData A' U').grid) :=
        parts.hit k A U ops pk i j v hit
      have branch : TPath T X LLL.next (L.store mid r.grid)
          (L.store (LLL.active p m d k (paid+1) pk' wb) (LLL.initialData A' U').grid) :=
        TPath.cond (Port.reg 29) _ test (L.publicStore _ _ ctl (by simp [temps])) hT wtag
          (fun _ => yes) (fun neg => False.elim (by rw [tag] at neg; omega))
      have tail := ih A' U' paid pk' (Visit.swap v hit)
      have run := TPath.more ((k+1 : ℕ) : ℤ) guard (by positivity) (L.publicStore _ _) (ready.seq branch) tail hT wk
      rw [result]
      exact run

private theorem partsWord {T X p m d W} (hp : 257 < p) (B : Mat m d)
    (sw : StartWidths₃ T X p m d W B) (rest : LLLRest T X p m d hp B) :
    LLLParts T X p m d hp B where
  start := rest.start
  pass := by
    intro n A U ops pk v
    obtain ⟨_,_,vw⟩ := rest.widths n A U ops pk v
    have choose := rest.choose n A U ops pk v
    cases d with
    | zero => exact passZeroT hp B A U n ops pk sw.room sw.address sw.rows vw choose
    | succ d =>
      exact passChooseT hp B A U n ops pk (Nat.zero_lt_succ _) (limit_le sw.room) sw.address
        (by have := sw.operands.rnd; omega) sw.rows vw.wA vw.wC vw.wV vw.wW vw.wd vw.SW vw.uw
        vw.rw' vw.hD vw.wF vw.wpk vw.wdiff choose
  hit := by
    intro n A U ops pk i j v hit
    obtain ⟨_,_,vw⟩ := rest.widths n A U ops pk v
    exact hitWordT hp A U n _ _ _ i j hit (Nat.zero_lt_of_lt i.isLt) (limit_le sw.room) sw.address sw.rows
      ((Nat.size_le_size v.fuel_le).trans sw.fuel) vw.wC vw.wV
  stop := by
    intro n A U ops pk v _
    obtain ⟨_,_,vw⟩ := rest.widths n A U ops pk v
    apply stopT hp B A U n ops pk (limit_bounds hp (limit_le sw.room)).1 sw.address
    rw [Nat.add_right_comm]
    exact vw.wF

/-- The complete LLL kernel; the counter is bounded by its bit length. -/
theorem lllRegsP_any₃ (w : Window) {m d W : ℕ} (B : Mat m d) (p : ℕ) (hp : 257<p)
    (funds : SlideLLL.Numerical hp B) (start : StartWidths₃ w.hi (w.env 0).width p m d W B)
    (visits : VisitBounds₂ (w.env 0).width B) :
    Top.PRule w LLL.arrayCode (LLL.owned p m d) [reg 160 m,reg 161 d,reg 164 p,basis p B]
      [reg 194 (LLL.uBase p m d),reg 216 (C5.lll B).localOps,reg 217 (C5.lll B).peak,
        change (LLL.uBase p m d) (C5.lll B).out] (C5.lll B).work := by
  have lim := limit_le start.room
  obtain ⟨top,dim⟩ := limit_bounds hp lim
  have parts := partsWord hp B start (lllRest₃ hp B start visits)
  have pre := TPath.ofB (prepareB (LLL.layout p m d hp (fun _ => none)) (LLL.bare B).grid
    p m d hp lim start.address)
  have run := loopWordT hp B parts top start.address (by omega) start.fuel _ _ _ _ _ Visit.start
  rw [LLL.fromBasis_eq] at run
  exact lllRegsP w B p hp funds ((pre.seq (parts.start.seq run)).safe w le_rfl le_rfl)

/-- The same register, frame and fee rule for callers reserving the fuel value. -/
theorem lllRegsP_any₂ (w : Window) {m d W : ℕ} (B : Mat m d) (p : ℕ) (hp : 257<p)
    (funds : SlideLLL.Numerical hp B) (start : StartWidths₂ w.hi (w.env 0).width p m d W B)
    (visits : VisitBounds₂ (w.env 0).width B) :
    Top.PRule w LLL.arrayCode (LLL.owned p m d) [reg 160 m,reg 161 d,reg 164 p,basis p B]
      [reg 194 (LLL.uBase p m d),reg 216 (C5.lll B).localOps,reg 217 (C5.lll B).peak,
        change (LLL.uBase p m d) (C5.lll B).out] (C5.lll B).work :=
  lllRegsP_any₃ w B p hp funds start.toWordFuel visits

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
