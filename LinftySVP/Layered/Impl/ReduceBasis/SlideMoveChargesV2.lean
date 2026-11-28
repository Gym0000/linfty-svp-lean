import LinftySVP.Layered.Impl.ReduceBasis.SlideCountedSweepV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSweepFrame
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open SlideShort (Layout)

/-- Give the first or later sweep move exactly its controller's reservation,
using the actual operand at the advance, including occurrences with equal data. -/
def ChargeV2 {m d k h} (o : Oracle) (B : Mat m d) (l : Layout m d k h) (U : Change d)
    (s : Ledger) (i n debit : ℕ) :=
  ∀ v : SlideArena.Prefix (s.calls++(C5.moveAt o B U i n false).calls) h,
    moveFeeV2 o B U l s i n v+debit ≤ (C5.moveAt o B U i n false).work

def TailChargesV2 {m d k h} (o : Oracle) (B : Mat m d) (l : Layout m d k h) :
    ℕ → ℕ → Change d → Ledger → Prop
  | 0,_,_,_ => True
  | n+1,i,U,s =>
    let r := C5.moveAt o B U i (d-i) false
    ChargeV2 o B l U s i (d-i) 12 ∧ TailChargesV2 o B l n (i+1) r.out (s.afterRun r)

def ChargesV2 {m d k h} (o : Oracle) (B : Mat m d) (l : Layout m d k h) (U : Change d)
    (s : Ledger) (outer : ℕ) :=
  let q := d-k
  let r := C5.moveAt o B U 0 q false
  ChargeV2 o B l U s 0 q (13+outer) ∧ TailChargesV2 o B l (max (k-1) q-q+1) q r.out (s.afterRun r)

private theorem tailBill {a A t T : ℕ} (now : a+12≤A) (next : t≤T+3) : 12+a+t≤A+T+3 := by omega

private theorem firstBill {f a A t T : ℕ} (now : a+(13+f)≤A) (next : t≤T+3) : f+10+a+t≤A+T := by omega

private theorem tail_le {m d k h} (o : Oracle) (B : Mat m d) (l : Layout m d k h) (n i : ℕ)
    (U : Change d) (s : Ledger) (pay : TailChargesV2 o B l n i U s)
    (hit : SlideArena.Prefix (s.calls++(SlideSweep.remaining o B i n U).calls) h) :
    tailStepsV2 o B l n i U s ≤ (SlideSweep.remaining o B i n U).work+3 := by
  induction n generalizing i U s with
  | zero => exact le_rfl
  | succ n ih =>
    let r := C5.moveAt o B U i (d-i) false
    let rest := SlideSweep.remaining o B (i+1) n r.out
    have pos : SlideArena.Prefix ((s.calls++r.calls)++rest.calls) h := by
      simpa only [SlideSweep.remaining_succ,SlideHistory.bind_calls,List.append_assoc,r,rest] using hit
    let v := pos.left
    rw [SlideSweep.remaining_succ,work_bind,tailStepsV2,itemStepsV2,dite_eq_left v]
    exact tailBill (pay.1 v) (ih (i+1) r.out (s.afterRun r) pay.2 pos)

theorem sweep_le {m d k h} (o : Oracle) (B : Mat m d) (l : Layout m d k h) (U : Change d)
    (past : List Query) (pay : ChargesV2 o B l U (initialLedger past) (SlideSweep.frameReserve d))
    (hit : SlideArena.Prefix (past++(C5.primalSweep o B k U).calls) h) :
    sweepStepsV2 o B l U past ≤ (C5.primalSweep o B k U).work := by
  let q := d-k
  let s := initialLedger past
  let r := C5.moveAt o B U 0 q false
  let n := max (k-1) q-q+1
  let rest := SlideSweep.remaining o B q n r.out
  have pos : SlideArena.Prefix ((s.calls++r.calls)++rest.calls) h := by
    simpa only [SlideSweep.model,SlideHistory.bind_calls,List.append_assoc,s,initialLedger,q,n,rest,r] using hit
  rw [SlideSweep.model,work_bind,sweepStepsV2,itemStepsV2,dite_eq_left pos.left]
  exact firstBill (pay.1 pos.left) (tail_le o B l n q r.out (s.afterRun r) pay.2 pos)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSweepFrame
