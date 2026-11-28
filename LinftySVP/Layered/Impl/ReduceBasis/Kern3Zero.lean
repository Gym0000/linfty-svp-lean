import LinftySVP.Layered.Impl.ReduceBasis.Kern3Address

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Preprocessing FasterSVP.GDD26

/-- Tables with zero columns still execute the counter setup and its exit test. -/
theorem zeroTable {T X K} (l : Layout K) (h : Headers) (g : Grid K) (body : Text) (rank : h 1=some 0)
    (free : Gram.Free Gram.cols h) (hi : 257 ≤ T) (hx : T.size ≤ X) :
    TPath T X (Gram.cols.code body) (l.store h g) (l.store h g) :=
  TPath.ofB (counterB Gram.cols l h (fun _ => g) 0 body 0 rank free.1 free.2 hi (Nat.zero_le _) hx
    (fun i => i.elim0))

theorem iterationZeroT {T X p m h W} (hp : 257<p) (bg : Store) (sh : LLL.Shape p m 0 h) (A : Mat m 0) (U : Change 0)
    (wd : Widths m W X) (sw : SizeWidth A 0 W)
    (fc : Gram.Free Gram.cols h) (prior : Gram.Free Gram.prior h) (fr : Gram.Free Gram.rows h)
    (room : addressTop p m 0 ≤ T) (hx : T.size ≤ X) (mT : m ≤ T)
    (choose : TPath T X LLLCache.code ((LLL.layout p m 0 hp bg).store h (LLL.reducedData A U).grid)
      ((LLL.layout p m 0 hp bg).store (LLL.tagged h (LLLCache.tagValue (reduceSuffix A 0))) (LLL.reducedData A U).grid)) :
    let l := LLL.layout p m 0 hp bg
    TPath T X LLL.iteration (l.store h (LLL.initialData A U).grid)
      (l.store (LLL.tagged h (LLLCache.tagValue (reduceSuffix A 0))) (LLL.reducedData A U).grid) := by
  intro l
  have f := sizePassT hp bg (trimShape sh).static A U wd sw (trimFree fc) (trimFree prior) (trimFree fr)
    (trimmedHead hp room sh) (limit_le room) hx mT (Nat.zero_le _)
  have size := recoverB (LLL.reduce hp bg sh.static A U fc prior fr) f (trim_inc _ _ h)
  have eq : LLL.sizedData A U=LLL.reducedData A U := by
    simp only [LLL.sizedData,LLL.reducedData,show reduceSuffix A 0=A from Subsingleton.elim ..]
    congr 1 <;> exact Subsingleton.elim .. 
  rw [eq] at size
  have empty := zeroTable (T := T) (X := X) l h (LLL.reducedData A U).grid
  have close (body : Text) := empty body sh.static.rank fc (limit_bounds hp (limit_le room)).1 hx
  exact (TPath.ofB size).seq ((close _).seq ((close _).seq ((close _).seq choose)))

private theorem addBaseT {T X K} (l : Layout K) (h : Headers) (g : Grid K) (a b c : ℕ)
    (x : h 60=some (a : ℤ)) (y : h 50=some (b : ℤ)) (z : h 55=some (c : ℤ))
    (top : 257 ≤ T) (wa : bits (a : ℤ) ≤ X) (wb : bits (b : ℤ) ≤ X)
    (wab : bits ((a : ℤ)+b) ≤ X) (wc : bits (c : ℤ) ≤ X) :
    TPath T X (arithmetic LLL.addBase) (l.store h g) (l.store (Function.update h 60 (some ((a : ℤ)+b+c))) g) := by
  have ok : defined LLL.addBase h := by simp [LLL.addBase,defined,Arith.ready,Arith.update,Arith.dst,x,y,z]
  have bd : ArithBd X LLL.addBase h := by
    simp only [LLL.addBase,ArithBd,Arith.update,Arith.val,Arith.dst,x,y,Option.getD_some,
      Function.update_of_ne (show (55 : Port)≠(60 : Port) by decide),z]
    exact ⟨⟨wa,wb⟩,⟨wab,wc⟩,trivial⟩
  have eq : result LLL.addBase h=Function.update h 60 (some ((a : ℤ)+b+c)) := by
    simp only [result,LLL.addBase,Arith.update,Arith.val,Arith.dst,x,y,Option.getD_some,
      Function.update_of_ne (show (55 : Port)≠(60 : Port) by decide),z,Function.update_self,Function.update_idem]
  rw [←eq]
  exact TPath.ofB (arithB l g top LLL.addBase h ok bd)

private theorem addTransformT {T X K} (l : Layout K) (h : Headers) (g : Grid K) (a b w : ℤ)
    (x : h 60=some a) (y : h 50=some b) (eq : a+b=w) (top : 257 ≤ T) (wa : bits a ≤ X) (wb : bits b ≤ X) :
    TPath T X (arithmetic LLL.addTransform) (l.store h g) (l.store (Function.update h 60 (some w)) g) := by
  have ok : defined LLL.addTransform h := by simp [LLL.addTransform,defined,Arith.ready,x,y]
  have bd : ArithBd X LLL.addTransform h := by simp [LLL.addTransform,ArithBd,x,y,wa,wb]
  have run := TPath.ofB (arithB l g top LLL.addTransform h ok bd)
  simpa only [result,LLL.addTransform,Arith.update,Arith.val,Arith.dst,x,y,Option.getD_some,eq] using run

/-- Empty-column charged pass. The row meter and the fee arithmetic still run. -/
theorem passZeroT {T X p m W W' : ℕ} (hp : 257 < p) (B A : Mat m 0) (U : Change 0) (n ops pk : ℕ)
    (room : addressTop p m 0 ≤ T) (hx : T.size ≤ X) (mT : m ≤ T)
    (vw : VisitWidths X W W' B A U ops pk) :
    let l := LLL.layout p m 0 hp (fun _ => none)
    let wb := C5.width B
    let a := LLL.initialData A U
    let b := LLL.reducedData A U
    let w := LLL.chargeWidth B A (reduceSuffix A 0) (LLL.updated A U)
    let tag := LLLCache.tagValue (reduceSuffix A 0)
    let h := LLL.active p m 0 (n+1) (ops+1) pk wb
    let h₂ := Function.update (Function.update h (50 : Port) (some (C5.width A : ℤ))) (60 : Port) (some (C5.width A : ℤ))
    TPath T X LLLCache.code (l.store h₂ b.grid) (l.store (LLL.tagged h₂ tag) b.grid) →
    TPath T X LLL.chargedIteration (l.store h a.grid)
      (l.store (LLL.tagged (LLL.active p m 0 (n+1) (ops+arithmeticFee w+1) (max pk w) wb) tag) b.grid) := by
  intro l wb a b w tag h h₂ choose
  let wa := C5.width A
  let wc := C5.width (reduceSuffix A 0)
  let wv := C5.width (intMatrixRat (LLL.updated A U))
  have sum : (w : ℤ) = wb+wa+wc+wv := by simp [w,LLL.chargeWidth,wb,wa,wc,wv] <;> ring
  have bound {z : ℤ} (pos : 0 ≤ z) (cap : z ≤ wb+wa+wc+wv) : bits z ≤ X :=
    nat_bits_le pos (sum ▸ cap) vw.wW
  have two : 2 ≤ X := by have := vw.wd.rnd; omega
  have top := (limit_bounds hp (limit_le room)).1
  let h₁ := Function.update h (50 : Port) (some (wa : ℤ))
  let h₃ := LLL.tagged h₂ tag
  let h₄ := Function.update h₃ (50 : Port) (some (wc : ℤ))
  let h₅ := Function.update h₄ (60 : Port) (some ((wa : ℤ)+wc+wb))
  let h₆ := Function.update h₅ (50 : Port) (some (wv : ℤ))
  let h₇ := Function.update h₆ (60 : Port) (some (w : ℤ))
  have s := LLL.activeShape p m 0 (n+1) (ops+1) pk wb
  have s₂ := (s.set 50 (by simp [LLL.ShapeSlot]) (wa : ℤ)).set 60 (by simp [LLL.ShapeSlot]) (wa : ℤ)
  have s₃ := s₂.set 29 (by simp [LLL.ShapeSlot]) (tag : ℤ)
  have s₅ : LLL.Shape p m 0 h₅ := by
    exact (s₃.set 50 (by simp [LLL.ShapeSlot]) _).set 60 (by simp [LLL.ShapeSlot]) _
  have b1 : bits (wa : ℤ) ≤ X := bound (by positivity) (by omega)
  have b2 : bits (wc : ℤ) ≤ X := bound (by positivity) (by omega)
  have b6 : bits (wv : ℤ) ≤ X := bound (by positivity) (by omega)
  have meter := basisMeterAny hp (fun _ => none) s a ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ room hx two mT vw.wA b1
  have save := moveB l h₁ a.grid (fun _ _ hz => hz) (Port.reg 50) 60 (wa : ℤ) (by simp [h₁]) (by decide) top b1
  have iter := iterationZeroT hp (fun _ => none) s₂ A U vw.wd vw.SW ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ room hx mT choose
  have red := basisMeterAny hp (fun _ => none) s₃ b ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ room hx two mT vw.wC b2
  have e55 : h₄ 55=some (wb : ℤ) := rfl
  have b3 := bound (z := (wa : ℤ)+wc) (by positivity) (by omega)
  have b4 := bound (z := (wb : ℤ)) (by positivity) (by omega)
  have adds := addBaseT l h₄ b.grid wa wc wb rfl rfl e55 top b1 b2 b3 b4
  have um := changeMeterZero hp (fun _ => none) s₅ b (LLL.updated A U) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ room hx two b6
  have b5 := bound (z := (wa : ℤ)+wc+wb) (by positivity) (by omega)
  have last := addTransformT l h₆ b.grid ((wa : ℤ)+wc+wb) wv w rfl rfl (by rw [sum]; ring) top b5 b6
  have bill := billT l h₇ b.grid w (ops+1) pk rfl rfl rfl ⟨rfl,rfl⟩ top vw.wF vw.wpk vw.wW vw.wdiff
  rw [show ops+arithmeticFee w+1=ops+1+arithmeticFee w by omega]
  exact recoverT (LLL.chargedPath hp (fun _ => none) B A U (n+1) (ops+1) pk)
    (meter.seq ((TPath.ofB save).seq (iter.seq (red.seq (adds.seq (um.seq (last.seq bill)))))))
    (fun _ _ hz => hz)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern3
