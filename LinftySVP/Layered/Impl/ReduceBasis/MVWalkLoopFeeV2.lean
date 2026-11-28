import LinftySVP.Layered.Impl.ReduceBasis.MVWalkIterationFeeV2
import LinftySVP.Layered.Impl.ReduceBasis.MVWalkLoop
import LinftySVP.Layered.Impl.ReduceBasis.MVCountedScanTime

/-! The whole walk loop along the same run as `loop_path`: every guard,
every iteration and the closing guard stay inside the frozen walk work, with
a reserve that grows with the scale's bit length and the rank. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 12000

theorem walk_work {m d} (B : Mat m d) (V : List (Coeff d)) (t : Point m) (n f : ℕ) (z : Coeff d) :
    (C5.walk B V t n f z).work=(C5.walk B V t n f z).localOps := by
  simp [Run.work,calls_nil]

theorem loop_count {m d B t V p s tp vp zp xp n a} (h : @Frame m d B t V p s tp vp zp xp n a)
    (k : ℕ) (z : Coeff d) (vec : CoeffAt a zp z) (ops pk : ℕ) (left : a remaining.val=((k+1 : ℕ) : ℤ))
    (cash : Ledger a ops pk) :
    Executed.count (.whilePos remaining iteration) a+(50+16*n.size+32*d) ≤ (C5.walk B V t n (k+1) z).work := by
  induction k using Nat.strong_induction_on generalizing a z ops pk with
  | h k ih =>
    let f := choice B t V z
    let D := iterationWrites m d zp xp
    have member : ctl∈D := Finset.mem_union_left _ (by decide : ctl∈iterationRegs)
    have on : 0 < a remaining.val := by rw [left]; positivity
    obtain ⟨b,one,ab,rem,val,paid⟩ := iteration_path h z vec k ops pk left cash
    have price := iteration_paid h z vec k ops pk left cash
    have small : (if V=[] then 8 else 0) ≤ 8 := by split <;> omega
    let e := b.update ctl 1
    have reset : SameOutside {ctl} b e := (SameOutside.refl _ _).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    have ef := ab.update member 1
    have v' := val.bank reset (by decide)
    have bill := paid.keep reset (by decide) (by decide)
    have cur := (reset remaining.val (by decide)).trans rem
    have model := model_step B V t n k z
    rw [walk_work,model]
    dsimp only
    by_cases active : (n : ℚ)<f.out.1
    · let y := moved n z f.out.2
      have vy : CoeffAt e zp y := by simpa [active,f,y] using v'
      have re : e remaining.val=(k : ℤ) := by simpa [active,f] using cur
      have tailEq : tailRun B V t n k z=C5.walk B V t n k y := by
        simp only [tailRun,show (n : ℚ)<(choice B t V z).out.1 from active,ite_true]; rfl
      rw [tailEq]
      cases k with
      | zero =>
        have off : ¬0 < e remaining.val := by rw [re]; decide
        rw [Executed.whileMore on one (Physical.stop off),Executed.stop off]
        have last : (C5.walk B V t n 0 y).localOps=1 := rfl
        rw [last]
        omega
      | succ j =>
        have be : Ledger e (ops+fee B t V n z) (max pk (peakAt B t V n z)) := by
          simpa [active,f,lastFee] using bill
        obtain ⟨u,tail,_,_,_,_⟩ := loop_path (h.keep ef) j y vy _ _ re be
        have rest := ih j (Nat.lt_succ_self _) (h.keep ef) y vy _ _ re be
        rw [walk_work] at rest
        rw [Executed.whileMore on one tail]
        omega
    · have ze : e remaining.val=0 := by simpa [f,active] using cur
      have off : ¬0 < e remaining.val := by rw [ze]; decide
      have tailEq : (tailRun B V t n k z).localOps=0 := by
        simp only [tailRun,show ¬(n : ℚ)<(choice B t V z).out.1 from active,ite_false]; rfl
      rw [tailEq,Executed.whileMore on one (Physical.stop off),Executed.stop off]
      omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Walk
