import LinftySVP.Layered.Impl.Terminal.SeekRows

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Kit Termination
open private advanced_back from LinftySVP.Layered.Impl.Terminal.RowsEnd

variable {w : Window} {n L R : ℕ} {d : GroupView w n L R} {i k : ℕ} {m : Memory}

theorem Cursor.control (c : Cursor d i k m) : Cursor d i k (m.update ctl 1) :=
  c.follow ((SameOutside.refl _ _).update (includes d.tables.spill).2.2.2.2.2.2 1)
    (advanced_back c.advanced d.tables.low) (by simp [Finsupp.update_apply,show ctl=256 by rfl,c.live])

theorem addressed_control {s a b : ℕ} {m : Memory} (p : Addresses s a b m) (low : 257 < s) : Addresses s a b (m.update ctl 1) := by
  obtain ⟨x,y,ph,ex,go,c⟩ := p
  constructor <;> simp (disch := omega) [Finsupp.update_apply,show ctl=256 by rfl, *] <;> (repeat' split) <;> omega

theorem Ticket.control (t : Ticket d i k m) : Ticket d i k (m.update ctl 1) := by
  have low := d.tables.low
  obtain ⟨⟨l,r,addr⟩,row,pos⟩ := t
  exact ⟨⟨l,r,addressed_control addr low⟩,by simpa [Finsupp.update_apply,show ctl=256 by rfl,show d.tables.spill+24≠256 by omega] using row,
    by simpa [Finsupp.update_apply,show ctl=256 by rfl,show d.tables.spill+25≠256 by omega] using pos⟩

theorem Action.control (h : Action d i k m) : Action d i k (m.update ctl 1) := by
  cases h with
  | found ticket bound r eq addr after => exact .found ticket.control bound r eq (addressed_control addr d.tables.low) after
  | skip yes right next => exact .skip yes right next.control
  | advance next => exact .advance next.control

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
