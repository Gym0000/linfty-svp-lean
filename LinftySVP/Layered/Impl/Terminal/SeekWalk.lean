import LinftySVP.Layered.Impl.Terminal.SeekActive
import LinftySVP.Layered.Impl.Terminal.SeekSuffix

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Kit Termination Directory Search.Terminal

variable {w : Window} {n L R : ℕ}
def remaining (d : GroupView w n L R) (i k : ℕ) := (d.lefts.length-i)*(d.maxRank+1)+(d.maxRank-k)

private theorem row_decrease (d : GroupView w n L R) {i k : ℕ} (hi : i < d.lefts.length) :
    d.remaining (i+1) 0 < d.remaining i k := by
  have eqn : d.lefts.length-i=(d.lefts.length-(i+1))+1 := by omega
  simp only [remaining,Nat.sub_zero,eqn,Nat.add_mul,Nat.one_mul]
  omega

def Found (d : GroupView w n L R) (m : Memory) := ∃ (i k : ℕ) (hi : i < d.lefts.length) (r : Fin R),
  Ticket d i k m ∧ d.rightAt d.lefts[i] k=some r ∧
    Addresses d.tables.spill (d.lhs+d.lefts[i].val*d.stride) (d.rhs+r.val*d.stride) m ∧ k+1 ≤ d.maxRank

def Outcome (d : GroupView w n L R) (fee dst : ℕ) (xs : List Radix.Record) (m u : Memory) : Prop :=
  (SameOutside (scanWrites d.tables.spill) m u ∧ Found d u) ∨
  (SameOutside (scanWrites d.tables.spill ∪ GroupCount.beginWrites d.tables.spill) m u ∧
    GroupCount.Begins d.tables.spill n d.stop L fee dst d.stride xs u)

private theorem prepend {d : GroupView w n L R} {m v u fee dst xs} (f : SameOutside (scanWrites d.tables.spill) m v)
    (o : Outcome d fee dst xs v u) : Outcome d fee dst xs m u := by
  rcases o with ⟨a,h⟩|⟨a,h⟩
  · exact Or.inl ⟨f.trans a,h⟩
  · exact Or.inr ⟨(f.mono Finset.subset_union_left).trans a,h⟩

private theorem run_remaining (d : GroupView w n L R) (fee dst : ℕ) (xs : List Radix.Record) (score : ℕ) :
    ∀ i k m, d.remaining i k=score → i ≤ d.lefts.length → k ≤ d.maxRank →
      Heap d m → Cursor d i k m → Remainder d fee dst xs m →
      ∃ u t, FuelPath (.whilePos 178 NoPairs.stepBody) m u t ∧
        t ≤ score*(12*n+73)+(21*xs.length+75) ∧ Outcome d fee dst xs m u := by
  induction score using Nat.strong_induction_on with
  | h score ih =>
    intro i k m eq ib kb page cursor suffix
    by_cases hi : i < d.lefts.length
    · obtain ⟨v,j,body,cost,f,act⟩ := active_body d page cursor hi kb
      have go : 0 < m (178 : Fin 256).val := by change 0 < m 178; rw [cursor.live]; decide
      have control := (includes d.tables.spill).2.2.2.2.2.2
      let back := v.update ctl 1
      have fr : SameOutside (scanWrites d.tables.spill) m back := f.update control 1
      have next (i' k' : ℕ) (ix : i' ≤ d.lefts.length) (rk : k' ≤ d.maxRank) (decrease : d.remaining i' k' < d.remaining i k)
          (cur : Cursor d i' k' v) : ∃ u t, FuelPath (.whilePos 178 NoPairs.stepBody) m u t ∧
            t ≤ score*(12*n+73)+(21*xs.length+75) ∧ Outcome d fee dst xs m u := by
        have small : d.remaining i' k' < score := eq ▸ decrease
        obtain ⟨u,t,tail,b,out⟩ := ih _ small i' k' back rfl ix rk (page.framed fr) cur.control (suffix.framed fr)
        have scale := Nat.mul_le_mul_right (12*n+73) (Nat.succ_le_of_lt small)
        change (d.remaining i' k'+1)*(12*n+73) ≤ score*(12*n+73) at scale
        rw [Nat.add_mul,Nat.one_mul] at scale
        exact ⟨u,_,(show FuelPath _ _ _ _ from ⟨w,body⟩).more go tail,by omega,prepend fr out⟩
      cases act with
      | found ticket ok r actual addr bound =>
        have off : ¬0 < back 178 := by simp [back,Finsupp.update_apply,show ctl=256 by rfl,addr.exitSeek]
        have tail := FuelPath.done (r := (178 : Fin 256)) NoPairs.stepBody off
        have pos : 0 < score := (Nat.zero_le _).trans_lt (eq ▸ row_decrease (k := k) d hi)
        have pay := Nat.le_mul_of_pos_left (12*n+73) pos
        exact ⟨_,_,(show FuelPath _ _ _ _ from ⟨w,body⟩).more go tail,by omega,
          Or.inl ⟨fr.update control 1,i,k,ok,r,ticket.control.control,actual,addressed_control (addressed_control addr d.tables.low) d.tables.low,bound⟩⟩
      | skip light h nextCursor =>
        have max_ : d.maxRank=d.rights.length := by simp [maxRank,light]
        apply next i (k+1) ib (by omega) _ nextCursor
        simp only [remaining]; omega
      | advance cur => exact next (i+1) 0 hi (Nat.zero_le _) (row_decrease d hi) cur
    · have ix : i=d.lefts.length := by omega
      obtain ⟨u,t,run,b,f,out⟩ := begin_suffix page (ix ▸ cursor) suffix
      exact ⟨u,t,run,by omega,Or.inr ⟨f,out⟩⟩

theorem seek_loop (d : GroupView w n L R) {i k fee dst : ℕ} {xs : List Radix.Record} {m : Memory}
    (iBound : i ≤ d.lefts.length) (kBound : k ≤ d.maxRank) (h : Heap d m) (c : Cursor d i k m) (suffix : Remainder d fee dst xs m) :
    ∃ u t, FuelPath (.whilePos 178 NoPairs.stepBody) m u t ∧
      t ≤ d.remaining i k*(12*n+73)+(21*xs.length+75) ∧ Outcome d fee dst xs m u :=
  run_remaining d fee dst xs _ i k m rfl iBound kBound h c suffix

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
