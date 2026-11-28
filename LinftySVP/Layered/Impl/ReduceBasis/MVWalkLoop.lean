import LinftySVP.Layered.Impl.ReduceBasis.MVWalkIteration

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

def tailRun {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (n k : ℕ) (z : Coeff d) :=
  let r := choice B t V z
  if (n : ℚ)<r.out.1 then C5.walk B V t n k (moved n z r.out.2) else paid 0 z

theorem model_step {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (n k : ℕ) (z : Coeff d) :
    C5.walk B V t n (k+1) z=
      let tail := tailRun B V t n k z
      ⟨tail.out,fee B t V n z+tail.localOps,tail.calls,max (peakAt B t V n z) tail.peak⟩ := by
  have view (x : Coeff d) : (vectorView x).read=x := by funext i; simp [vectorView]
  simp only [C5.walk,Bind.bind,C5.arithmetic,view,Pure.pure,paid,tailRun,fee,peakAt,stepWidth,arg,choice,
    moved,Face.no_calls,List.nil_append,Nat.add_assoc,max_assoc]
  rfl

theorem calls_nil {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (n f : ℕ) (z : Coeff d) :
    (C5.walk B V t n f z).calls=[] := by
  induction f generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [model_step]; by_cases h : (n : ℚ)<(choice B t V z).out.1 <;> simp [tailRun,h,ih,paid]

theorem loop_path {m d B t V p s tp vp zp xp n a} (h : @Frame m d B t V p s tp vp zp xp n a)
    (k : ℕ) (z : Coeff d) (vec : CoeffAt a zp z) (ops pk : ℕ) (left : a remaining.val=((k+1 : ℕ) : ℤ))
    (cash : Ledger a ops pk) :
    let r := C5.walk B V t n (k+1) z
    ∃ u, Physical (.whilePos remaining iteration) a u ∧ SameOutside (iterationWrites m d zp xp) a u ∧
      u remaining.val=0 ∧ CoeffAt u zp r.out ∧ Ledger u (ops+r.localOps) (max pk r.peak) := by
  induction k using Nat.strong_induction_on generalizing a z ops pk with
  | h k ih =>
    intro r
    let f := choice B t V z
    let D := iterationWrites m d zp xp
    let opCost := fee B t V n z
    let stepPk := peakAt B t V n z
    have member : ctl∈D := Finset.mem_union_left _ (by decide : ctl∈iterationRegs)
    have on : 0 < a remaining.val := by rw [left]; positivity
    obtain ⟨b,one,ab,rem,val,paid⟩ := iteration_path h z vec k ops pk left cash
    let e := b.update ctl 1
    have reset : SameOutside {ctl} b e := (SameOutside.refl _ _).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    have ef := ab.update member 1
    have v' := val.bank reset (by decide)
    have bill := paid.keep reset (by decide) (by decide)
    have cur := (reset remaining.val (by decide)).trans rem
    let close := e.update ctl 1
    have cf : SameOutside {ctl} e close := (SameOutside.refl _ _).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    have stop (zero : e remaining.val=0) : Physical (.whilePos remaining iteration) a close :=
      Physical.more on one (Physical.stop (by rw [zero]; decide))
    have far : SameOutside D a close := ef.trans (cf.mono (Finset.singleton_subset_iff.mpr member))
    by_cases active : (n : ℚ)<f.out.1
    · let y := moved n z f.out.2
      have vy : CoeffAt e zp y := by simpa [active,f,y] using v'
      have re : e remaining.val=(k : ℤ) := by simpa [active,f] using cur
      have be : Ledger e (ops+opCost+lastFee k) (max pk stepPk) := by simpa [active,f,opCost,stepPk] using bill
      cases k with
      | zero =>
        have ze : e remaining.val=0 := re
        refine ⟨_,stop ze,far,(cf _ (by decide)).trans ze,?_,?_⟩
        · simpa only [r,model_step,tailRun,show (n : ℚ)<(choice B t V z).out.1 from active,ite_true,
            C5.walk,C5.paid] using vy.bank cf (by decide)
        · simpa [r,model_step,tailRun,active,f,C5.walk,C5.paid,lastFee,opCost,stepPk,Nat.add_assoc] using
            be.keep cf (by decide) (by decide)
      | succ j =>
        have be' : Ledger e (ops+opCost) (max pk stepPk) := by simpa [lastFee] using be
        obtain ⟨u,tail,eu,rz,ans,billed⟩ := ih j (Nat.lt_succ_self _) (h.keep ef) y vy _ _ re be'
        refine ⟨u,Physical.more on one tail,ef.trans eu,rz,?_,?_⟩
        · simpa only [r,model_step,tailRun,show (n : ℚ)<(choice B t V z).out.1 from active,ite_true] using ans
        · simpa only [r,model_step,tailRun,show (n : ℚ)<(choice B t V z).out.1 from active,ite_true,
            opCost,stepPk,Nat.add_assoc,max_assoc] using billed
    · have ze : e remaining.val=0 := by simpa [f,active] using cur
      refine ⟨_,stop ze,far,(cf _ (by decide)).trans ze,?_,?_⟩
      · simpa [r,model_step,tailRun,active,f,C5.paid] using v'.bank cf (by decide)
      · simpa [r,model_step,tailRun,active,f,C5.paid] using bill.keep cf (by decide) (by decide)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
