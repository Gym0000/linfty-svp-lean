import LinftySVP.Layered.Impl.ReduceBasis.Kern4Widths
import LinftySVP.Layered.Impl.ReduceBasis.Kern3Identity
import LinftySVP.Layered.Impl.ReduceBasis.Kern3Potential
import LinftySVP.Layered.Impl.ReduceBasis.Kern3Choose

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
open Algorithm Structured Kit ArrayKernel C5 Kern Kern2 Kern3 Preprocessing FasterSVP.GDD26
open LLL

private theorem fuelWordT {T X p m d h} (hp : 257 < p) (bg : Store) (s : Gram.Static p m d h) (a : Gram.Data m d)
    (fr : Gram.Free Gram.rows h) (fc : Gram.Free Gram.cols h) (sq : ∀ j, a.square j=some (gsSq a.basis j))
    (E : Top.FillArray.Env T X (Gram.layout p m d hp bg) h) (mT : m ≤ T) (dT : d ≤ T)
    (wq : ∀ i j, Rational.Width (a.basis i j) X) (wD : (denominator a.basis).size ≤ X)
    (pw : PotentialWidths a.basis (SlideLLL.potentialWidth a.basis)) (wide : 2*SlideLLL.potentialWidth a.basis+1 ≤ X)
    (fuelWord : (initialFuel a.basis).size ≤ X) :
    let l := Gram.layout p m d hp bg
    TPath T X fuelCode (l.store h a.grid) (l.store (fuelHeaders h a.basis) (work a (denominator a.basis) d).grid) := by
  intro l
  let D := denominator a.basis
  let P := lllPotential D a.basis
  let h₁ := Function.update h (31 : Port) (some (D : ℤ))
  let h₂ := Function.update h₁ (32 : Port) (some ((D : ℤ)*D))
  let h₃ := Function.update h₂ (45 : Port) (some P.num)
  let h₄ := Function.update h₃ (46 : Port) (some (bits P.num : ℤ))
  let g := work a D d
  have den := Top.FillArray.denominatorB hp bg s a fr fc E mT dT wq wD
  have mul := Top.FillArray.arithB (T := T) (X := X) l a.grid [.mul 32 31 31] h₁
    (by simp [defined,Arith.ready,h₁]) E.hT
    (by simpa [Top.FillArray.ArithWidths,Top.FillArray.ArithWords,h₁,D,addressBits,FasterSVP.RAM.bitsN] using wD)
  have mul' : BPath T X (ArrayKernel.arithmetic [.mul 32 31 31]) (l.store h₁ a.grid) (l.store h₂ a.grid) 1 := by
    simpa [h₂,h₁,result,Arith.update,Arith.val,Arith.dst] using mul
  let st := updatedStatic (updatedStatic s 31 (by decide) (D : ℤ)) 32 (by decide) ((D : ℤ)*D)
  have E' : Top.FillArray.Env T X l h₂ := (E.data 31 (by decide) D).data 32 (by decide) ((D:ℤ)*D)
  have pot := Kern3.potentialB hp bg st a pw (by simp [h₂,D]) (by simpa [h₂,h₁,Gram.Free,Gram.cols] using fc)
    sq E' dT wide
  have pW : Rational.Width P X := by
    simpa only [P,D,LLL.pot_full] using width_mono (pw.partialWidth d) (show SlideLLL.potentialWidth a.basis ≤ X by omega)
  have get := Top.FillArray.readFieldB (a := g.grid) E' st.productAt (by decide) false 45 P
    (by simp [g,work,P,D,Gram.Data.grid]) pW
  have read : BPath T X (readField Gram.productCell false 45) (l.store h₂ g.grid) (l.store h₃ g.grid) 10 := get
  have two : 2 ≤ X := by unfold SlideLLL.potentialWidth at wide; omega
  have count := Kern2.bitsB l h₃ g.grid 45 46 P.num (by simp [h₃]) E.hT two pW.num
  have ok : defined fuelOps h₄ := by simp [fuelOps,defined,Arith.ready,Arith.update,Arith.val,Arith.dst,h₄,Function.update_apply]
  have size : bits P.num=P.num.natAbs.size := rfl
  have small : bits P.num + 1 ≤ initialFuel a.basis := by
    change P.num.natAbs.size+1 ≤ 4*(P.num.natAbs.size+1)
    omega
  have hT := E.hT
  have bounded : Kern.ArithBd X fuelOps h₄ := by
    simp [fuelOps,Kern.ArithBd,Arith.update,Arith.val,Arith.dst,h₄,Function.update_apply]
    (repeat' apply And.intro) <;> first
      | exact bits_le (by positivity) (by omega) E.hX
      | exact ab_le (by omega) E.hX
      | exact bits_le (by positivity) (by omega) fuelWord
      | exact ab_le (by omega) fuelWord
  have add := Kern.arithB l g.grid E.hT fuelOps h₄ ok bounded
  have eq : result fuelOps h₄=fuelHeaders h a.basis := by
    simp [fuelOps,result,Arith.update,Arith.val,Arith.dst,fuelHeaders,initialFuel,Function.update_idem,h₄,h₃,h₂,h₁,
      D,P,size,bits,mul_comm]
  rw [eq] at add
  exact TPath.ofB (den.seq (mul'.seq (pot.seq (read.seq (count.seq add)))))

set_option maxHeartbeats 1000000 in
theorem startT₃ {T X p m d W : ℕ} (hp : 257 < p) (B : Mat m d) (sw : StartWidths₃ T X p m d W B) :
    let l := layout p m d hp (fun _ => none)
    TPath T X startCode (l.store (headers p m d) (bare B).grid)
      (l.store (active p m d (initialFuel B) (arithmeticFee (initialWidth B)+1) (initialWidth B) (C5.width B))
        (initialData B 1).grid) := by
  intro l
  let h := headers p m d
  let a := bare B
  let g := {a with gram := Gram.stage B d}
  let f := {a with gram := work (Gram.stage B d) (denominator B) d}
  let hf := fuelHeaders h B
  let hw := Function.update hf (50 : Port) (some (C5.width B : ℤ))
  let hb := result startOps hw
  let w := initialWidth B
  have shape : Shape p m d h := Shape.initial _ _ _
  obtain ⟨hT,dT⟩ := limit_bounds hp (limit_le sw.room)
  have E (bg : Store) := gramEnv hp sw.room sw.address (headOK hp sw.room) bg
  have gs : TPath T X Gram.code (l.store h a.grid) (l.store h g.grid) := by
    dsimp only [l]; rw [gramStore,gramStore]
    change TPath T X _ ((Gram.layout p m d hp _).store h (Gram.Data.start B).grid) _
    rw [show Gram.Data.start B=Gram.stage B 0 by simp [Gram.Data.start,Gram.stage]]
    exact TPath.ofB (Kern.tableB (E _) sw.operands shape.static.toStatic B ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
      sw.gram (gramLimit_le sw.room) sw.rows (by omega))
  have fuel : TPath T X fuelCode (l.store h g.grid) (l.store hf f.grid) := by
    dsimp only [l]; rw [gramStore,gramStore]
    exact fuelWordT hp _ shape.static.toStatic (Gram.stage B d) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
      (by intro j; simp [Gram.stage]) (.ofEnv (E _)) sw.rows (by omega)
      (fun i j => width_mono (sw.gram.basis i j) sw.operands.le) sw.denominator sw.potential sw.product sw.fuel
  have sf : Shape p m d hf := by
    simp only [hf,fuelHeaders]
    repeat apply Shape.set _ _ (by simp [ShapeSlot]) _
    exact shape
  have two : 2 ≤ X := by have := sw.operands.rnd; omega
  have wb : (C5.width B).size ≤ X := (Nat.size_le_size (Nat.le_add_right ..)).trans sw.initial
  have meter := basisMeterAny hp (fun _ => none) sf f ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ sw.room sw.address two sw.rows
    (fun i j => width_mono (sw.gram.basis i j) sw.operands.le) wb
  have ok : defined startOps hw := by
    simp [startOps,defined,Arith.ready,Arith.update,Arith.val,Arith.dst,hw,hf,h,fuelHeaders,headers,
      SizePass.headers,Gram.headers,Function.update_apply]
  have wp : (bits (lllPotential (denominator B) B).num).size ≤ X :=
    (Nat.size_le_size (Nat.le_add_left ..)).trans sw.initial
  have bounded : Kern.ArithBd X startOps hw := by
    simp [startOps,Kern.ArithBd,Arith.update,Arith.val,Arith.dst,hw,hf,h,fuelHeaders,headers,
      SizePass.headers,Gram.headers,Function.update_apply]
    (repeat' apply And.intro) <;> first | exact wb | exact wp | exact bits_le (T := T) (by norm_num) (by omega) sw.address | exact ab_le (by omega) sw.address
  have prep := Kern.arithB l f.grid hT startOps hw ok bounded
  have wx : hb 60=some (w : ℤ) := by
    simp [hb,hw,hf,h,startOps,result,Arith.update,Arith.val,Arith.dst,fuelHeaders,w,initialWidth,headers,
      SizePass.headers,Gram.headers,show ∀ z : ℤ, bits z=z.natAbs.size from fun _ => rfl]
  have bill := billT l hb f.grid w 1 0 wx rfl rfl ⟨rfl,rfl⟩ hT sw.ledger (by simp [FasterSVP.RAM.bits]) sw.initial
    (by simpa using (bits_nat sw.initial))
  let ho := Function.update (Function.update hb (56 : Port) (some ((1+arithmeticFee w : ℕ) : ℤ))) 57 (some ((max 0 w : ℕ) : ℤ))
  have so : Shape p m d ho := by
    dsimp only [ho,hb,hw,startOps,result,Arith.update,Arith.dst]
    repeat apply Shape.set _ _ (by simp [ShapeSlot]) _
    exact shape
  have unit := identityT hp (fun _ => none) so f ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ sw.room sw.address
  exact recoverT (startPath hp (fun _ => none) B) (gs.seq (fuel.seq (meter.seq ((TPath.ofB prep).seq (bill.seq unit)))))
    (fun _ _ hz => hz)

open LLLCache in
theorem chooseT₂ {T X W p m d h} (hp : 257 < p) (bg : Store) (sh : LLL.Shape p m d h)
    (A : Mat m d) (U : Change d) (fresh : h 16=none) (free : Gram.Free counter h)
    (room : addressTop p m d ≤ T) (hX : T.size ≤ X) (cw : ChooseWidths₂ X W A) :
    let l := LLL.layout p m d hp bg
    let a := LLL.reducedData A U
    TPath T X LLLCache.code (l.store h a.grid) (l.store (LLL.tagged h (tagValue (reduceSuffix A 0))) a.grid) := by
  intro l a
  let C := reduceSuffix A 0
  let base := LLL.cacheBase p m d
  let back := LLL.shadow p hp bg a
  have sep := (LLL.cache_bounds (m := m) (d := d) hp).1
  have cap : base+7*(d-1) ≤ T := by
    have lim := limit_le room
    change base+8*d ≤ T at lim
    omega
  have dt := (limit_bounds hp (limit_le room)).2
  let cs := (trimShape sh).cache
  let E (b : Store) := gramEnv hp room hX (trimmedHead hp room sh) b
  have f := cacheBuildT hp sep back cs C cw.gram cw.operands E (gramLimit_le room) cap (by omega)
    (trim_of_none fresh) (trimFree free)
  have seq := f.seq (cacheScanT hp sep back cs C cap (by omega) hX cw.lovasz)
  apply recoverT (LLL.choose hp bg sh.cache C a rfl fresh free) seq
  rw [LLL.gramStore]
  exact trim_inc _ _ _

theorem lllRest₃ {T X p m d W : ℕ} (hp : 257<p) (B : Mat m d)
    (start : StartWidths₃ T X p m d W B) (visits : VisitBounds₂ X B) : LLLRest T X p m d hp B where
  start := startT₃ hp B start
  choose := by
    intro n A U ops pk v h
    have s := LLL.activeShape p m d (n+1) (ops+1) pk (C5.width B)
    have sh := (s.set 50 (by simp [LLL.ShapeSlot]) (C5.width A : ℤ)).set 60 (by simp [LLL.ShapeSlot]) (C5.width A : ℤ)
    obtain ⟨_,cw⟩ := (visits n A U ops pk v).1
    exact chooseT₂ hp (fun _ => none) sh A U rfl ⟨rfl,rfl⟩ start.room start.address cw
  widths n A U ops pk v := (visits n A U ops pk v).2

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
