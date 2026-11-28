import LinftySVP.Layered.Impl.Terminal.EventLoop

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Execution
open Algorithm Model Termination Moments

theorem setup_paid_model {x : ScanPacket} (mode next : State x) (b : Candidate x.a.B) (cash clock price : ℕ) (closed : Bool)
    (tail : List (Events.Event x.a.n)) (head : mode.events=Events.Event.setup price::tail)
    (rest : tail=(if closed then [Events.Event.close] else [])++next.events) (ok : price ≤ cash) :
    modelEnd mode b cash clock=modelEnd next b (cash-price) (clock+price+(if closed then 3 else 0)) := by
  unfold modelEnd
  rw [head,List.foldl_cons,rest]
  have debit : Events.advance x.fee ((⟨b,none⟩,cash),clock) (.setup price)=((⟨b,none⟩,cash-price),clock+price) := by
    simp [Events.advance,ok]
  rw [debit,spent_close]

theorem report_paid_model {x : ScanPacket} (mode next : State x) (b : Candidate x.a.B) (cash clock : ℕ) (closed : Bool)
    (pair : Vec x.a.n × Vec x.a.n) (tail : List (Events.Event x.a.n)) (head : mode.events=Events.Event.report pair::tail)
    (rest : tail=(if closed then [Events.Event.close] else [])++next.events) (ok : x.fee ≤ cash) :
    modelEnd mode b cash clock=modelEnd next (applyPair b pair) (cash-x.fee) (clock+2*x.fee+(if closed then 3 else 0)) := by
  unfold modelEnd
  rw [head,List.foldl_cons,rest]
  have debit : Events.advance x.fee ((⟨b,none⟩,cash),clock) (.report pair)=((⟨applyPair b pair,none⟩,cash-x.fee),clock+2*x.fee) := by
    simp [Events.advance,ok]
  rw [debit,spent_close]

theorem setup_short_model {x : ScanPacket} (mode : State x) (b : Candidate x.a.B) (cash clock price : ℕ)
    (tail : List (Events.Event x.a.n)) (head : mode.events=Events.Event.setup price::tail) (no : cash < price) :
    modelEnd mode b cash clock=((⟨b,some .work⟩,0),clock+3) := by
  unfold modelEnd; rw [head,List.foldl_cons]
  have reject : Events.advance x.fee ((⟨b,none⟩,cash),clock) (.setup price)=((⟨b,some .work⟩,0),clock+3) := by
    simp [Events.advance,Nat.not_le_of_lt no]
  rw [reject,Events.stopped (stop := rfl)]

theorem report_short_model {x : ScanPacket} (mode : State x) (b : Candidate x.a.B) (cash clock : ℕ)
    (pair : Vec x.a.n × Vec x.a.n) (tail : List (Events.Event x.a.n)) (head : mode.events=Events.Event.report pair::tail) (no : cash < x.fee) :
    modelEnd mode b cash clock=((⟨b,some .work⟩,0),clock+(2*x.fee+3)) := by
  unfold modelEnd; rw [head,List.foldl_cons]
  have reject : Events.advance x.fee ((⟨b,none⟩,cash),clock) (.report pair)=((⟨b,some .work⟩,0),clock+(2*x.fee+3)) := by
    simp [Events.advance,Nat.not_le_of_lt no]
  rw [reject,Events.stopped (stop := rfl)]

end LinftySVP.Layered.Main.Impl.Terminal.Execution
