import LinftySVP.Layered.Impl.Merge.SeekCursor

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Cursor
open Algorithm Structured Kit Model
open Machine (Reg)

theorem bank_high {d : Finset ℕ} (small : d ⊆ StartBank.writes) {m z : Memory} (keep : SameOutside d m z)
    {i : ℕ} (high : 256 < i) : z i = m i :=
  keep _ (fun hi => by have lt := (Finset.mem_Icc.mp (small hi)).2; omega)

theorem same_output {A : Instance} {m z : Memory} {acc : List (Vec A.n)}
    {D : Finset ℕ} (f : SameOutside D m z) (small : D ⊆ StartBank.writes) (h : Buffer.Stored A acc m) : Buffer.Stored A acc z := by
  have high : 256 < A.output := by
    have := A.w.above; dsimp [Instance.output,Instance.ids,Instance.offsets,Instance.base,Instance.b,Frame.start]; omega
  exact Buffer.preserve h (fun i lo _ => bank_high small f (by omega))

theorem same_table {A : Instance} {m z : Memory} {D : Finset ℕ} (f : SameOutside D m z) (small : D ⊆ StartBank.writes)
    (h : A.table m) : A.table z := by
  have high : 256 < A.base := by have := A.w.above; dsimp [Instance.base,Instance.b,Frame.start]; omega
  exact A.table_keep h (fun i lo _ => bank_high small f (by omega))

theorem move_carry {A : Instance} {m z : Memory} {acc cash} (h : Carry A acc cash m)
    {D : Finset ℕ} (f : SameOutside D m z) (small : D ⊆ StartBank.writes) (pins : Disjoint Bank.slots D)
    (updates : ∀ r ∈ Machine.savedRegs, r.val ∈ D → bits (z r.val) ≤ (A.w.env 0).width)
    (pay : z 44 = (cash:ℤ)) (len : z 63 = (acc.length:ℤ)) (phase : z 65 = 0) (status : z 66 = 0) : Carry A acc cash z :=
  ⟨⟨StartBank.packet h.live.packet (f.mono small),Bank.pins_keep h.live.pins f pins,Bank.widths_keep h.live.widths f updates⟩,
    same_table f small h.table,same_output f small h.retained,pay,len,phase,status⟩

private theorem control (m : Memory) : SameOutside ({ctl}:Finset ℕ) m (m.update ctl 1) :=
  (SameOutside.refl _ m).update (by simp) 1
private theorem low {i : ℕ} (h : i < 256) (m : Memory) : (m.update ctl 1) i = m i := by
  simp [show ctl=256 from rfl,Finsupp.update_apply,ne_of_lt h]

theorem ready_control {A : Instance} {c acc cash m} (h : Ready A c acc cash m) : Ready A c acc cash (m.update ctl 1) := by
  let car := h.carry
  let row := h.row
  have data := move_carry car (control m) (by decide) (by decide) (by
    intro r _ mem; have eq : r.val=256 := by simpa [show ctl=256 from rfl] using mem
    have := r.isLt; omega)
    ((low (by decide) m).trans car.money) ((low (by decide) m).trans car.len)
    ((low (by decide) m).trans car.phase) ((low (by decide) m).trans car.status)
  exact ⟨data,⟨(low (by decide) m).trans row.left,(low (by decide) m).trans row.leftCount,
    (low (by decide) m).trans row.key,(low (by decide) m).trans row.reports,(low (by decide) m).trans row.rank⟩,
    (low (by decide) m).trans h.active⟩

theorem closed_control {A : Instance} {acc stop m} (h : Closed A acc stop m) : Closed A acc stop (m.update ctl 1) := by
  have f := control m
  exact ⟨StartBank.packet h.packet (f.mono (by decide)),Bank.pins_keep h.pins f (by decide),same_output f (by decide) h.stored,
    (low (by decide) m).trans h.count,(low (by decide) m).trans h.guard,(low (by decide) m).trans h.done,(low (by decide) m).trans h.status⟩

theorem search_control {A : Instance} {pre xs acc cash m} (h : SearchResult A pre xs acc cash m) :
    SearchResult A pre xs acc cash (m.update ctl 1) := by
  rcases h with ⟨closed,none⟩|⟨c,h,next,num⟩
  · exact .inl ⟨closed_control closed,none⟩
  · exact .inr ⟨c,ready_control h,next,num⟩

end LinftySVP.Layered.Main.Impl.Merge.Cursor
