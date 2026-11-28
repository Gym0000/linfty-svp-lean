import LinftySVP.Layered.Impl.ReduceBasis.MVWordPaths

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

def billWrites : Finset ℕ := {47,126,127,216,217,ctl}
structure Ledger (v : Memory) (ops pk : ℕ) : Prop where
  opsVal : v ledger.val=(ops : ℤ)
  peakVal : v peak.val=(pk : ℤ)

theorem Ledger.keep {m u D ops pk} (l : Ledger m ops pk) (fr : SameOutside D m u)
    (o : ledger.val∉D) (p : peak.val∉D) : Ledger u ops pk := ⟨(fr _ o).trans l.1,(fr _ p).trans l.2⟩

theorem charge_path (m : Memory) (n ops pk : ℕ) (arg : m widthArg.val=(n : ℤ))
    (old : Ledger m ops pk) (lit : Literals m) :
    ∃ v, Physical charge m v ∧ SameOutside billWrites m v ∧ Ledger v (ops+arithmeticFee n) (max pk n) := by
  let bill : Ops := [.add 126 widthArg two,.mul 126 126 126,.mul 126 126 126,.mul 126 126 126,
    .const 127 64,.mul 126 126 127,.add ledger ledger 126]
  let a := evalBlock bill m
  have st := Physical.blockRun bill m (by simp [bill,Named.Op.lower])
  have fr : SameOutside ({126,127,216} : Finset ℕ) m a := evalBlock_frame (by
    simp [bill,ledger,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have arg0 : m 154=(n : ℤ) := arg
  have ops0 : m 216=(ops : ℤ) := old.1
  have pk0 : m 217=(pk : ℤ) := old.2
  have updated : a 216=((ops+arithmeticFee n : ℕ) : ℤ) := by
    simp [a,bill,widthArg,two,ledger,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      arg0,ops0,lit.2.2,arithmeticFee]
    ring
  let test : I := .sub flag widthArg peak
  let b := (test.lower bank 0).eval a false
  have testPath := Physical.instruction test a (by simp [test,Named.Op.lower])
  have fTest : SameOutside {47} a b := (SameOutside.refl _ _).update (by decide : 47∈({47} : Finset ℕ)) _
  have ga := (fr 154 (by decide)).trans arg0
  have pa := (fr 217 (by decide)).trans pk0
  have guard : b 47=(n : ℤ)-pk := by
    simp [b,test,flag,widthArg,peak,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ga,pa]
  have fb : SameOutside billWrites m b := (fr.mono (by decide)).trans (fTest.mono (by decide))
  have paid := (fTest 216 (by decide)).trans updated
  by_cases h : pk<n
  · let yes := mov peak widthArg
    have copy := Physical.instruction yes b (by simp [yes,mov,Named.Op.lower])
    have on : 0 < b 47 := by rw [guard]; omega
    have step := Physical.yes (r := flag) (b := (.skip : Text)) on copy
    let v := (yes.lower bank 0).eval b false
    have change : SameOutside billWrites m v := fb.update (by decide : 217∈billWrites) _
    have val := (fTest 154 (by decide)).trans ga
    have zeroB := (fb 44 (by decide)).trans lit.1
    refine ⟨v,st.seq ((testPath.seq step).seq (Physical.skip _)),change,?_⟩
    constructor <;> simp [v,yes,mov,peak,ledger,widthArg,zero,Named.Op.lower,bank,Op.eval,
      Finsupp.update_apply,val,zeroB,paid,max_eq_right h.le]
  · have off : ¬0 < b 47 := by rw [guard]; omega
    have branch := Physical.no (r := flag) (a := op (mov peak widthArg)) off (Physical.skip b)
    refine ⟨_,st.seq ((testPath.seq branch).seq (Physical.skip _)),fb.update (by decide) 1,?_⟩
    have keep := (fTest 217 (by decide)).trans pa
    constructor <;> simp [ledger,peak,show ctl=256 from rfl,Finsupp.update_apply,paid,keep,max_eq_left (by omega : n≤pk)]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
