import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Pair

/-! # The terminal loop from every cursor state

Strong induction on the work balance: every paid event strictly decreases it. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl.Basic
open Main.Impl.Terminal Main.Impl.Compose Main.Impl.Terminal.Termination Moments
open Main.Impl.Terminal.Execution Main.Impl.Terminal.Termination.ScanPacket Directory Directory.ModelGroups Seek

theorem setup_credit {x : ScanPacket} (first : ℕ) (gr : Gr x) (gs : List (Gr x)) :
    1000 ≤ (State.setup first gr gs).credit := by
  change 1000 ≤ (1+(items x gr).length)*scanReserve x.a.n+reservation x gs
  unfold scanReserve
  nlinarith

theorem tail_all {s : Image} {L : ℕ} {x : ScanPacket} (c : Ctx s L x)
    (paidCov : Covers s.prices need) (d : Catalog x) (masks : ∀ i, (d.masks i).val = Occurrences.mask x i)
    (F : HProp) : ∀ cash E b J, TailP s L x d F E b cash J := by
  intro cash
  induction cash using Nat.strong_induction_on with
  | h cash ih =>
  intro E b J
  have fpos := x.fee_positive
  have rs := reserve_small x.a.n x.a.S
  have gc := guardCost_val
  have hfee : x.fee = overhead x.a.n x.a.S := rfl
  have sr : 1000 ≤ scanReserve x.a.n := by unfold scanReserve; omega
  rcases E with _|⟨e,rest⟩
  · exact tail_done c d F b cash J
  by_cases ne : ∃ mode m, Head s x d F (e :: rest) b cash J mode m
  swap
  · exact PSim.of_false fun mode m h => ne ⟨mode,m,h⟩
  obtain ⟨mode0,m0,h0⟩ := ne
  cases e with
  | close =>
    exfalso
    rcases events_cases mode0 with ⟨_,he⟩|⟨_,_,_,_,_,_,he⟩|⟨_,_,_,_,_,_,_,_,_,he⟩ <;>
      rw [h0.events] at he <;> cases he
  | setup k =>
    obtain ⟨first0,gr0,gs0,_,sub0,loc0,_,kf0,_⟩ := setup_view c masks h0
    have size := group_reservation c.available.1.2.1 sub0 loc0
    rw [← kf0] at size
    by_cases paid : k ≤ cash
    · refine tail_paid c (body_setup c d masks F k rest b cash J paid) (ih (cash-k) (by omega) _ _ _)
        h0.inc (by have := h0.rows; omega) ?_ ?_ ?_ ?_
      · intro mode m h
        obtain ⟨_,_,_,_,_,_,ready,_⟩ := setup_view c masks h
        exact ready.active
      · intro mode m h
        obtain ⟨first,gr,gs,rfl,_⟩ := setup_view c masks h
        have := setup_credit (x := x) first gr gs
        simp only [runCost,if_pos paid]
        rw [runCost_close x _ rest (cash-k)]
        omega
      · simp only [runBest,if_pos paid]; exact runBest_close x rest (cash-k) b
      · simp only [runJournal,if_pos paid]; exact runJournal_close x rest (cash-k) J
    · refine tail_refused c d F _ b cash J false k size.2 (by omega) ?_ (by simp [runBest,paid])
        (by simp [runJournal,paid]) ?_
      · intro mode m h
        obtain ⟨first,gr,gs,rfl,_⟩ := setup_view c masks h
        have := setup_credit (x := x) first gr gs
        simp only [runCost,if_neg paid]
        omega
      · intro mode m h
        obtain ⟨_,_,_,_,_,_,ready,_,cell,_⟩ := setup_view c masks h
        exact ⟨ready.active,ready.phase,fun e => absurd e (by decide),fun _ => cell⟩
  | report p =>
    by_cases paid : x.fee ≤ cash
    · have inc' := (update_norm b (p.1-p.2)).trans h0.inc
      have rows' : (J.push x.a.B (p.1-p.2)).rows.length+(cash-x.fee) ≤ s.prices.slots x.a := by
        have := push_rows_le x.a.B J (p.1-p.2); have := h0.rows; omega
      refine tail_paid c (body_pair c d F p rest b cash J paid) (ih (cash-x.fee) (by omega) _ _ _)
        inc' rows' ?_ ?_ ?_ ?_
      · intro mode m h
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,addr,_⟩ := pair_view h
        exact addr.active
      · intro mode m h
        have bud := pair_budget paidCov c.available.1.2.1.1 c.math b (p.1-p.2)
        simp only [runCost,if_pos paid]
        rw [runCost_close x _ rest (cash-x.fee)]
        omega
      · simp only [runBest,if_pos paid,applyPair]; exact runBest_close x rest (cash-x.fee) _
      · simp only [runJournal,if_pos paid]; exact runJournal_close x rest (cash-x.fee) _
    · refine tail_refused c d F _ b cash J true x.fee (fee_affordable x) (by omega) ?_
        (by simp [runBest,paid]) (by simp [runJournal,paid]) ?_
      · intro mode m h
        simp only [runCost,if_neg paid]
        omega
      · intro mode m h
        obtain ⟨g,_,_,_,_,_,rfl,_,_,a,_,_,_,addr,_⟩ := pair_view h
        have rate := h.live.backing.slots (8,x.fee) (by simp [Catalog.fields])
        exact ⟨addr.active,by simp only [ite_true]; simpa only [a.spill] using addr.phase,
          fun _ => rate,fun e => absurd e (by decide)⟩

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
