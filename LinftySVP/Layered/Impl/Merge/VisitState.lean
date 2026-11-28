import LinftySVP.Layered.Impl.Merge.Parked
import LinftySVP.Layered.Impl.Merge.Advance
import LinftySVP.Layered.Impl.Merge.VisitLaw

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.VisitState
open Algorithm Structured Kit Model Schedule
open Machine (Reg)

structure Core (A : Instance) (c : Schedule.Cursor A) (acc : List (Vec A.n)) (cash : ℕ) (m : Memory) : Prop where
  live : Bank.Live A m
  table : A.table m
  out : Buffer.Stored A acc m
  cash : m 44 = cash
  len : m 63 = acc.length
  mode : m 65 = 0
  row : Cursor.Row A c m

def after {A : Instance} (c : Schedule.Cursor A) (acc : List (Vec A.n)) : Answer Bool → List (Vec A.n)
  | .ok b => VisitLaw.nextAcc c acc b
  | .error _ => acc

structure Returned (A : Instance) (c : Schedule.Cursor A) (acc : List (Vec A.n)) (cash : ℕ)
    (out : Answer Bool) (m : Memory) : Prop where
  core : Core A c (after c acc out) cash m
  status : m 66 = Retention.stop out

def decode (old : ℕ) (m : Memory) : Answer Bool :=
  if m 66 < 0 then
    if m 66 = -1 then .error .prime else if m 66 = -2 then .error .basis else
    if m 66 = -3 then .error .random else if m 66 = -4 then .error .list else .error .work
  else .ok (decide ((old:ℤ) < m 63))

theorem decode_eq {A : Instance} (c : Schedule.Cursor A) (acc : List (Vec A.n)) {m : Memory} (result : Answer Bool)
    (status : m 66 = Retention.stop result) (len : m 63 = ((after c acc result).length:ℤ)) :
    decode acc.length m = result := by
  cases result with
  | error e => cases e <;> simp [decode,status,Retention.stop,Stop.ctorIdx]
  | ok b => cases b <;> simp [decode,status,Retention.stop,len,after,VisitLaw.nextAcc]

theorem row_keep {A : Instance} {c : Schedule.Cursor A} {m z : Memory} (old : Cursor.Row A c m)
    (eq : ∀ r ∈ Machine.savedRegs, r.val ≠ 44 → r.val ≠ 63 → r.val ≠ 66 → z r.val=m r.val) : Cursor.Row A c z :=
  ⟨(eq 55 (by decide) (by decide) (by decide) (by decide)).trans old.left,
    (eq 56 (by decide) (by decide) (by decide) (by decide)).trans old.leftCount,
    (eq 67 (by decide) (by decide) (by decide) (by decide)).trans old.key,
    (eq 68 (by decide) (by decide) (by decide) (by decide)).trans old.reports,
    (eq 69 (by decide) (by decide) (by decide) (by decide)).trans old.rank⟩

theorem work {A : Instance} {c acc money m z} {cash : ℕ} (old : Cursor.Ready A c acc money m)
    (fit : A.ys.length ≤ Lcap A.n) (f : SameOutside (Work.writes A) m z) (live : Bank.Live A z)
    (pay : z 44 = (cash:ℤ))
    (eq : ∀ r ∈ Machine.savedRegs, r.val ≠ 44 → r.val ≠ 66 → z r.val=m r.val) : Core A c acc cash z := by
  have hi := Parked.retained_end fit old.carry.retained
  have base := (Parked.base_output A).2.2
  have pre := Nat.le_add_right A.output (acc.length*(2*A.n))
  exact ⟨live,A.table_keep old.carry.table (fun i lo lt => Parked.from_work f lo (by omega)),
    Buffer.preserve old.carry.retained (fun i lo lt => Parked.from_work f (base.trans lo) (by omega)),pay,
    (eq 63 (by decide) (by decide) (by decide)).trans old.carry.len,
    (eq 65 (by decide) (by decide) (by decide)).trans old.carry.phase,row_keep old.row (fun r hr n _ t => eq r hr n t)⟩

theorem test {A : Instance} {c : Schedule.Cursor A} {acc cash m z} (h : Core A c acc cash m)
    (f : SameOutside ReportTest.writes m z) (ptr : z 70 = (A.right+c.occurrence.val*(2*A.n):ℕ))
    (status : z 66 = Retention.stop (Draw.read z)) (ten : 10 ≤ (A.w.env 0).width) : Core A c acc cash z := by
  have rp := (Cursor.room c).2.2.2.trans h.live.packet.room
  have sub : ReportTest.writes ⊆ Finset.range 257 := by decide
  have base := (Parked.base_output A).2
  have high {i} (lt : 256 < i) := f i (fun mem => by have := Finset.mem_range.mp (sub mem); omega)
  exact ⟨Parked.test_live h.live f ptr (by omega) status ten,
    A.table_keep h.table (fun i lo _ => high (by omega)),Buffer.preserve h.out (fun i lo _ => high (by omega)),
    (f 44 (by decide)).trans h.cash,(f 63 (by decide)).trans h.len,(f 65 (by decide)).trans h.mode,
    ⟨(f 55 (by decide)).trans h.row.left,(f 56 (by decide)).trans h.row.leftCount,
      (f 67 (by decide)).trans h.row.key,(f 68 (by decide)).trans h.row.reports,(f 69 (by decide)).trans h.row.rank⟩⟩

theorem control {A : Instance} {c acc cash m} (h : Core A c acc cash m) : Core A c acc cash (m.update ctl 1) := by
  let D : Finset ℕ := {ctl}
  have f : SameOutside D m (m.update ctl 1) := (SameOutside.refl _ m).update (by decide) _
  have reg (r : Reg) : (m.update ctl 1) r.val=m r.val := f _ (fun hr => by
    have eq : r.val=256 := Finset.mem_singleton.mp hr; have := r.isLt; omega)
  exact ⟨⟨StartBank.packet h.live.packet (f.mono (by decide)),Bank.pins_keep h.live.pins f (by decide),
    fun r mem => (reg r).symm ▸ h.live.widths r mem⟩,
    Cursor.same_table f (by decide) h.table,Cursor.same_output f (by decide) h.out,(reg 44).trans h.cash,(reg 63).trans h.len,
    (reg 65).trans h.mode,row_keep h.row (fun r _ _ _ _ => reg r)⟩

end LinftySVP.Layered.Main.Impl.Merge.VisitState
