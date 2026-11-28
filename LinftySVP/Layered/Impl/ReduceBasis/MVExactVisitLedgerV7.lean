import LinftySVP.Layered.Impl.ReduceBasis.MVExactVisitTailWordsV7

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open private C5.matRead from LinftySVP.Layered.Proofs.C5.Slide

def visitSecondWidth {m d} (B : Mat m d) (j : ℕ) :=
  secondWidth (visitLifted B j) (visitInstalled B j).out (visitReturned B j)

def addLedger (l : ℕ × ℕ) (ops peak : ℕ) := (l.1+ops,max l.2 peak)

def visitArmLedger {m d} (B : Mat m d) (j : ℕ) :=
  let c := childRun (visitDual B j)
  addLedger (visitOldOps B j,visitOldPeak B j) c.localOps c.peak
def visitInstallLedger {m d} (B : Mat m d) (j : ℕ) :=
  let t := visitInstalled B j
  addLedger (visitArmLedger B j) t.localOps t.peak
def visitSecondLedger {m d} (B : Mat m d) (j : ℕ) :=
  let s := visitSecondWidth B j
  addLedger (visitInstallLedger B j) (arithmeticFee s) s
def visitReductionLedger {m d} (B : Mat m d) (j : ℕ) :=
  let t := lll (visitLifted B j)
  addLedger (visitSecondLedger B j) t.localOps t.peak

private theorem bind_loc {α β} (s : Run α) (f : α → Run β) :
    (s >>= f).localOps=s.localOps+(f s.out).localOps := rfl
private theorem bind_pk {α β} (s : Run α) (f : α → Run β) :
    (s >>= f).peak=max s.peak (f s.out).peak := rfl

theorem visitLedgerFinal {m d} (B : Mat m d) {j : ℕ} (hj : j<d) :
    let t := C5.tidy B (visitLastChange B j)
    let s := conditionPrefix B (j+1)
    addLedger (visitReductionLedger B j) t.localOps t.peak=(s.localOps,s.peak) := by
  dsimp only
  rw [prefix_succ B j hj]
  by_cases small : d-j<4
  all_goals
    simp only [visitReductionLedger,visitSecondLedger,visitInstallLedger,visitArmLedger,visitSecondWidth,
      visitLifted,visitLastChange,visitReturned,visitInstalled,visitDual,visitOldOps,visitOldPeak,firstWidth,
      secondWidth,addLedger,conditionAt,C5.matRead,childRun,small,↓reduceIte,bind_loc,bind_pk,
      C5.arithmetic,Nat.add_assoc,max_assoc]

theorem visitLedgerWords {m d p j} {B : Mat m d} {w : Window} (ad : SlideOracleV2.Admissible B)
    (hj : j<d) (fit : (reserveStar.budget p B).fits w) :
    let l := visitReductionLedger B j
    let s := conditionPrefix B (j+1)
    s.localOps.size≤(w.env 0).width ∧ s.peak.size≤(w.env 0).width ∧
      l.1.size≤(w.env 0).width ∧ l.2.size≤(w.env 0).width ∧
      (visitSecondLedger B j).1.size≤(w.env 0).width ∧ (visitSecondLedger B j).2.size≤(w.env 0).width := by
  intro l s
  have eq := visitLedgerFinal B hj
  have loc := congrArg Prod.fst eq
  have pk := congrArg Prod.snd eq
  change l.1+_ = s.localOps at loc
  change max l.2 _ = s.peak at pk
  have rr := reserve_prefix_counters B ad (j+1) (by omega)
  have wd : reserveWords m d (width B) ≤ (w.env 0).width := by
    have h := fit.2
    change reserveWords m d (width B)+_+2≤_ at h
    omega
  have wo : s.localOps.size≤(w.env 0).width := rr.2.1.trans wd
  have wp : s.peak.size≤(w.env 0).width := rr.2.2.trans wd
  have ro := (Nat.size_le_size (show l.1≤ s.localOps by omega)).trans wo
  have rp := (Nat.size_le_size ((le_max_left ..).trans pk.le)).trans wp
  refine ⟨wo,wp,ro,rp,?_,?_⟩
  · exact (Nat.size_le_size (Nat.le_add_right ..)).trans ro
  · exact (Nat.size_le_size (le_max_left ..)).trans rp

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
