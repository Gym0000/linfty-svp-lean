import LinftySVP.Layered.Impl.ReduceBasis.MVPreparedRankDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVRankSortDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVFaceDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
open Algorithm Structured Kit C5 ArrayKernel

/-- Only the final taken prefix can draw the outer query's remaining fee.
The same prefix also settles the startup, closing guard and output moves. -/
def VisitFees {m d} (B : Mat m d) (p allowance : ℕ) : Prop :=
  ∀ (r : ℕ) (more : r<d) (a : Memory), Frame B p r more.le a →
    Ledger a (prefixResult B r more.le).localOps (prefixResult B r more.le).peak →
    let C := subbasis B (r+1) more
    let R := representatives C (prefixResult B r more.le).out
    let F := filterFacets C R.out
    Executed.count next a+3+(if r+1=d then 19+5*d else 0) ≤
      R.work+F.work+(if r+1=d then allowance else 0)

private theorem work_next {m d} (B : Mat m d) (r : ℕ) (more : r<d) :
    let C := subbasis B (r+1) more
    let R := representatives C (prefixResult B r more.le).out
    (prefixResult B (r+1) more).work=(prefixResult B r more.le).work+R.work+(filterFacets C R.out).work := by
  intro C R
  change (rankFacets (r+1) C).work=_
  rw [rankFacets,Run.work_bind,Run.work_bind]
  exact (Nat.add_assoc ..).symm

private theorem loop_debit {m d p allowance} (B : Mat m d) (funds : VisitFees B p allowance)
    (r : ℕ) (within : r≤d) (a : Memory) (h : Frame B p r within a)
    (cash : Ledger a (prefixResult B r within).localOps (prefixResult B r within).peak) :
    ∃ b, Physical (.whilePos remaining next) a b ∧
      Executed.count (.whilePos remaining next) a+(prefixResult B r within).work+(if r<d then 19+5*d else 0) ≤
        (rankFacets d B).work+3+(if r<d then allowance else 0) := by
  by_cases more : r<d
  · have start : Ledger a (0+(prefixResult B r within).localOps) (max 0 (prefixResult B r within).peak) := by simpa
    obtain ⟨b,step,_,hb,paid⟩ := next_path Filter.body_correct h more 0 0 start
    have reset := (SameOutside.refl ({ctl} : Finset ℕ) b).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
    have cashB := paid.keep reset (by decide) (by decide)
    obtain ⟨u,tail,upper⟩ := loop_debit B funds (r+1) more _ hb.reset (by simpa using cashB)
    have on : 0<a remaining.val := by rw [h.left]; exact_mod_cast Nat.sub_pos_of_lt more
    have per := funds r more a h cash
    dsimp only at per
    have sum := work_next B r more
    dsimp only at sum
    refine ⟨u,Physical.more on step tail,?_⟩
    rw [Executed.whileMore on step tail,if_pos more,if_pos more]
    by_cases final : r+1=d
    · have stop : ¬r+1<d := by omega
      simp only [if_pos final,if_neg stop] at per upper
      omega
    · have keep : r+1<d := by omega
      simp only [if_neg final,if_pos keep] at per upper
      omega
  · obtain rfl : r=d := by omega
    have off : ¬0<a remaining.val := by rw [h.left]; simp
    refine ⟨_,Physical.stop off,?_⟩
    rw [Executed.stop off]
    simp [prefixResult,Nat.add_comm]
termination_by d-r
decreasing_by omega

theorem body_of_visit_fees {m d p allowance} (B : Mat m d) (hd : 0<d) (funds : VisitFees B p allowance)
    (a : Memory) (mat : BasisAt B p (2*d) a) (ar : a arena.val=(savedAt p m d : ℤ))
    (lit : Literals a) (cash : Ledger a 0 0) :
    Executed.count body a ≤ (rankFacets d B).work+allowance := by
  obtain ⟨b,boot,_,frame,paid⟩ := initial_path B a mat lit ar 0 0 cash
  obtain ⟨c,loop,upper⟩ := loop_debit B funds 0 (Nat.zero_le _) b frame (by simpa using paid)
  have entry := initial_count B a mat lit
  let os : Ops := [mov Enum.output facets,mov Enum.length count]
  have close := Physical.blockRun os c (by simp [os,mov,Named.Op.lower])
  let last := close.seq (Physical.skip _)
  change Executed.count (seqs (startParts++[.whilePos remaining next,block os])) a≤_
  rw [Executed.append_count (xs := startParts) (ys := [.whilePos remaining next,block os]) boot (loop.seq last)]
  change _+Executed.count (.seq (.whilePos remaining next) (.seq (block os) .skip)) b≤_
  rw [Executed.seq loop last,Executed.seq close (Physical.skip _),Executed.skip,Executed.block _ _ (by simp [os,mov,Named.Op.lower])]
  rw [if_pos hd,if_pos hd] at upper
  change Executed.count (.whilePos remaining next) b+1+(19+5*d) ≤ _ at upper
  change _+(_+(2+0))≤_
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit C5 ArrayKernel MV

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
