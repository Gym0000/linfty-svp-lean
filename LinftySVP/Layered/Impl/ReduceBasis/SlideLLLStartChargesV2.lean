import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLFuelChargesV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLTableFeesV2
import LinftySVP.Layered.Impl.ReduceBasis.KernSize

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit ArrayKernel C5 Kern SlideArrayCost LLL Preprocessing FasterSVP.GDD26
open private Gram.limitKey from LinftySVP.Layered.Impl.ReduceBasis.GramContract

def NaturalHeaders (h : Headers) := ∀ i z, h i=some z → 0 ≤ z
noncomputable def headerTop (h : Headers) := Finset.univ.sup (fun i => ((h i).getD 0).toNat)

theorem naturalHead {h : Headers} (pos : NaturalHeaders h) {T : ℕ} (le : headerTop h ≤ T) : Kern.HeadOK T h := by
  intro i z hz
  have lt := Finset.le_sup (f := fun j => ((h j).getD 0).toNat) (Finset.mem_univ i)
  rw [hz] at lt
  exact ⟨z.toNat,(Int.toNat_of_nonneg (pos i z hz)).symm,lt.trans le⟩

theorem headersNat (p m d : ℕ) : NaturalHeaders (LLL.headers p m d) := by
  intro i z hz
  unfold LLL.headers at hz
  split at hz <;> first
    | (obtain rfl := Option.some.inj hz; positivity)
    | (obtain ⟨_,rfl,_⟩ := Kern.sizeHeadOK (T := SizePass.limit p m d) le_rfl (Nat.zero_le _) i z hz; positivity)

theorem gramBudget {p m d T X} (hp : 257<p) (bg : Store) (h : Headers) (pos : NaturalHeaders h)
    (head : headerTop h ≤ T) (lim : Gram.limit p m d ≤ T) (lo : 257 ≤ T) (sz : T.size ≤ X) :
    Env T X (Gram.layout p m d hp bg) h :=
  ⟨naturalHead pos head,fun k => by
    change (Gram.layout p m d hp).addr k+2 ≤ T; have := Gram.limitKey hp k; omega,lo,sz⟩

def startFee {m d} (B : Mat m d) := Kern.gramSteps m d (SlideGramSize.gramWidth B)+
  (fuelFee B+(widthFee B+(4+(12+tableFee d d 18))))

theorem startPaid {p m d} (hp : 257 < p) (bg : Store) (B : Mat m d) (rank : FullColRank B) :
    let l := layout p m d hp bg
    let w := initialWidth B
    Within startCode (l.store (headers p m d) (bare B).grid)
      (l.store (active p m d (initialFuel B) (arithmeticFee w+1) w (C5.width B)) (initialData B 1).grid) (startFee B) := by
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
  let W := SlideGramSize.gramWidth B
  let V := potentialWidth B
  let D := denominator B
  let T := headerTop h+Gram.limit p m d+D+D*D+m+d+257
  let X := T.size+(1+m*(2*W+1))+(3*W+2)+(2*V+1)
  have env (rest : Store) : Env T X (Gram.layout p m d hp rest) h := by
    apply gramBudget hp rest h (headersNat p m d)
    all_goals dsimp only [T,X]; omega
  have one : 1 ≤ W := by
    dsimp only [W,SlideGramSize.gramWidth]; have v := Nat.one_le_pow 2 (C5.width B+2) (by omega); omega
  have wd : Widths m W X := by refine ⟨one,?_,?_,?_,?_⟩ <;> dsimp only [X] <;> omega
  have gs : Within Gram.code (l.store h a.grid) (l.store h g.grid) (Kern.gramSteps m d W) := by
    dsimp only [l]; rw [gramStore,gramStore]
    change Within Gram.code ((Gram.layout p m d hp (shadow p hp bg a)).store h (Gram.Data.start B).grid) _ _
    rw [show Gram.Data.start B=Gram.stage B 0 by simp [Gram.Data.start,Gram.stage]]
    obtain ⟨path,paid⟩ := Kern.tableB (env (shadow p hp bg a)) wd shape.static.toStatic B
      ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (SlideGramSize.gramOperands B rank)
      (by dsimp only [T]; omega) (by dsimp only [T]; omega) (by dsimp only [T]; omega)
    exact ⟨path,paid.steps⟩
  have fuel : Within fuelCode (l.store h g.grid) (l.store hf f.grid) (fuelFee B) := by
    dsimp only [l]; rw [gramStore,gramStore]
    exact fuelPaid hp (shadow p hp bg g) shape.static.toStatic (Gram.stage B d) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
      (by intro j; simp [Gram.stage]) rank (env _) (by dsimp only [T]; omega)
      (by change D ≤ T; dsimp only [T]; omega) (by change D*D ≤ T; dsimp only [T]; omega)
      (by change 2*V+1 ≤ X; dsimp only [X]; omega)
  have sf : Shape p m d hf := by
    simp only [hf,fuelHeaders]
    repeat apply Shape.set _ _ (by simp [ShapeSlot]) _
    exact shape
  have enc := basisMeterPaid hp bg sf.static f ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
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

  have unit := identityPaid (hp := hp) (bg := bg) (activeShape p m d (initialFuel B) (arithmeticFee w+1) w (C5.width B)).static a ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  have setup := Within.ofStraight ⟨prep⟩ (show SlideStraightCost.price (ArrayKernel.arithmetic startOps)=some 4 from rfl)
  have bill := Within.ofStraight ⟨ready⟩ (show SlideStraightCost.price billCode=some 12 from rfl)
  exact gs.seq (fuel.seq (enc.seq (setup.seq (bill.seq unit))))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
