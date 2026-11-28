import LinftySVP.Layered.Impl.ReduceBasis.LLLLoop

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

def bare {m d} (B : Mat m d) : StateData m d :=
  ⟨Gram.Data.start B,SizePass.stage B 0 0,fun _ _ => none,fun _ _ => none⟩

def startOps : List Arith := [.add 55 50 3,.add 60 55 46,.lit 56 1,.lit 57 0]
def startCode : Text := .seq Gram.code (.seq fuelCode (.seq basisWidth
  (.seq (ArrayKernel.arithmetic startOps) (.seq billCode identity))))
def code : Text := .seq startCode loopCode

theorem liftGramChange {p m d h h' t} (hp : 257 < p) (bg : Store) (a : StateData m d) (g : Gram.Data m d)
    (run : ∀ rest, Nonempty (Path t ((Gram.layout p m d hp rest).store h a.gram.grid)
      ((Gram.layout p m d hp rest).store h' g.grid))) :
    let l := layout p m d hp bg
    Nonempty (Path t (l.store h a.grid) (l.store h' {a with gram := g}.grid)) := by
  intro l
  rw [gramStore,gramStore]
  exact run _

theorem startPath {p m d} (hp : 257 < p) (bg : Store) (B : Mat m d) :
    let l := layout p m d hp bg
    let w := initialWidth B
    Nonempty (Path startCode (l.store (headers p m d) (bare B).grid)
      (l.store (active p m d (initialFuel B) (arithmeticFee w+1) w (C5.width B)) (initialData B 1).grid)) := by
  intro l w
  let h := headers p m d
  let a := bare B
  let g := {a with gram := Gram.stage B d}
  let f := {a with gram := work (Gram.stage B d) (denominator B) d}
  let hf := fuelHeaders h B
  let hw := Function.update hf (50 : Port) (some (C5.width B : ℤ))
  let hb := result startOps hw
  let ho := active p m d (initialFuel B) (arithmeticFee w+1) w (C5.width B)
  have shape : Shape p m d h := Shape.initial _ _ _
  have gs : Nonempty (Row l h Gram.code a.grid g.grid) := by
    apply liftGramChange hp bg a (Gram.stage B d)
    intro rest
    have zero : Gram.Data.start B=Gram.stage B 0 := by simp [Gram.Data.start,Gram.stage]
    change Nonempty (Row _ h Gram.code (Gram.Data.start B).grid (Gram.stage B d).grid)
    rw [zero]
    apply Gram.cols.run _ h (fun k => (Gram.stage B k).grid) d Gram.columnStep rfl rfl rfl
    intro j
    apply Gram.column_run (shape.static.toStatic.counter Gram.cols (by decide) (by decide) d j.val) B j
    · simp [Gram.cols,Counter.env]
    · exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
  have fuel : Nonempty (Path fuelCode (l.store h g.grid) (l.store hf f.grid)) := by
    apply liftGramChange hp bg g (work (Gram.stage B d) (denominator B) d)
    intro rest
    exact fuelPath hp rest shape.static.toStatic (Gram.stage B d) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
      (by intro j; simp [Gram.stage])
  have sf : Shape p m d hf := by
    simp only [hf,fuelHeaders]
    repeat apply Shape.set _ _ (by simp [ShapeSlot]) _
    exact shape
  obtain ⟨enc⟩ := basisWidthPath hp bg sf.static f ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  have ok : defined startOps hw := by
    simp [startOps,defined,Arith.ready,Arith.update,Arith.val,Arith.dst,hw,hf,h,fuelHeaders,headers,
      SizePass.headers,Gram.headers,Function.update_apply]
  obtain ⟨prep⟩ := arithPath l f.grid startOps hw ok
  have wx : hb 60=some (w : ℤ) := by
    simp [hb,hw,hf,h,startOps,result,Arith.update,Arith.val,Arith.dst,fuelHeaders,w,initialWidth,headers,
      SizePass.headers,Gram.headers,show ∀ z : ℤ, bits z=z.natAbs.size from fun _ => rfl]
  obtain ⟨payment⟩ := billPath l hb f.grid w 1 0 wx rfl rfl ⟨rfl,rfl⟩
  have ready : Path billCode (l.store hb f.grid) (l.store ho a.grid) := by
    apply payment.weaken
    apply Included.trans (b := l.store ho f.grid)
    · apply Gram.grid_le
      intro i z hz; rcases i with (k|k)|k
      · cases k <;> simp_all [a,bare,f,StateData.grid,SizePass.image,Gram.stage,Gram.Data.start,work,Gram.Data.grid]
      all_goals exact hz
    · apply headers_inc
      let scratch : Finset Port := {31,32,45,46,47,48,50,60}
      have unused (i : Port) (hi : i ∈ scratch) : ho i=none := by
        simp only [scratch,Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      intro i z hz
      have ne (j : Port) (hj : j∈scratch) : i≠j := by
        rintro rfl; rw [unused i hj] at hz; contradiction
      have z3 : h 3=some 0 := rfl
      by_cases f30 : i=30 <;> by_cases f55 : i=55 <;> by_cases f56 : i=56 <;> by_cases f57 : i=57
      all_goals simp [ho,active,hb,startOps,result,Arith.update,Arith.val,Arith.dst,hw,hf,fuelHeaders,
        Function.update_apply,f30,f55,f56,f57,ne 31 (by decide),ne 32 (by decide),ne 45 (by decide),
        ne 46 (by decide),ne 47 (by decide),ne 48 (by decide),ne 50 (by decide),ne 60 (by decide),z3,w,initialWidth,
        show ∀ v : ℤ, bits v=v.natAbs.size from fun _ => rfl,Nat.add_comm] at hz ⊢ <;> first | exact hz | simp_all

  obtain ⟨unit⟩ := identityPath (hp := hp) (bg := bg) (activeShape p m d (initialFuel B) (arithmeticFee w+1) w (C5.width B)).static a ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  exact ⟨(Classical.choice gs).seq ((Classical.choice fuel).seq (enc.seq (prep.seq (ready.seq unit))))⟩

theorem fullPath {p m d} (hp : 257 < p) (B : Mat m d) :
    let l := layout p m d hp (fun _ => none)
    let q := lll B
    Invocation l code (headers p m d) (active p m d 0 q.localOps q.peak (C5.width B)) (bare B).grid (onlyU q.out) := by
  intro l q bg
  obtain ⟨start⟩ := startPath hp bg B
  obtain ⟨run⟩ := loopPath hp bg B (initialFuel B) B 1 (arithmeticFee (initialWidth B)) (initialWidth B)
  rw [fromBasis_eq] at run
  exact ⟨start.seq run⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.LLL
