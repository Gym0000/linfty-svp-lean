import LinftySVP.Layered.Impl.Merge.VisitState
import LinftySVP.Layered.Impl.Merge.BodyText

/-! The true-draw path preserves the old retained words and every lookup
cell across the second physical guard. A full list keeps its old length. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.LimitPass
open Algorithm Structured Kit Model Schedule VisitState
open Machine (Reg)

private theorem len_bounds (A : Instance) {acc : List (Vec A.n)} {m} (fit : A.ys.length ≤ Lcap A.n)
    (old : Buffer.Stored A acc m) (sz : A.size) :
    acc.length ≤ A.w.hi ∧ 2*A.n ≤ A.w.hi ∧
      (acc.length < Lcap A.n → A.output+acc.length*(2*A.n)+2*A.n ≤ A.child.ptr-1) := by
  have hi := (A.child_fit sz).2.2
  have endAt := Parked.retained_end fit old
  have pos : 1 ≤ A.n := A.a.valid.1
  have lower := Nat.le_mul_of_pos_right acc.length (show 0 < 2*A.n by omega)
  refine ⟨by omega,(A.split sz fit).2.2.2.2.2.1.2.2.2.2.2,?_⟩
  intro room
  have p := A.addresses (acc.length+1) fit room
  rw [Nat.mul_succ,Nat.mul_comm (2*A.n) acc.length] at p
  omega

private theorem true_result {A : Instance} {c : Schedule.Cursor A} {acc cash m z}
    (h : Core A c acc cash m) (fit : A.ys.length ≤ Lcap A.n) (sz : A.size) (hi : acc.length ≤ A.w.hi)
    (f : SameOutside (Parked.limitWrites A acc.length) m z) (pkt : PacketData A.w A.req.payload z)
    (status : z 66 = ListGuard.reason A.n acc.length) (len : z 63 = (ListGuard.total A.n acc.length : ℕ))
    (row : acc.length < Lcap A.n → Key.Row z (A.output+acc.length*(2*A.n)) (c.x-c.y))
    (kept : ∀ r ∈ Machine.savedRegs, r.val ≠ 66 → r.val ≠ 63 → z r.val=m r.val)
    (z0 : z 12=0) (z1 : z 13=1) (z2 : z 14=2) (z3 : z 15=3) (wide : 2*Buffer.width A+1 ≤ (A.w.env 0).width) :
    Returned A c acc cash (VisitLaw.limit A.n acc.length (.ok true)) z := by
  have cap := Parked.retained_end fit h.out
  have base := (Parked.base_output A).2.2
  have past : A.output ≤ A.output+acc.length*(2*A.n) := Nat.le_add_right .. 
  have table := A.table_keep h.table (fun i lo lt => Parked.from_limit f lo (by omega) (by omega))
  have saved (i : ℕ) (lo : A.output ≤ i) (lt : i < A.output+acc.length*(2*A.n)) := Parked.from_limit f (base.trans lo) (by omega) lt
  have cp := (kept 44 (by decide) (by decide) (by decide)).trans h.cash
  have phase := (kept 65 (by decide) (by decide) (by decide)).trans h.mode
  have preserve := row_keep h.row (fun r mem _ n63 n66 => kept r mem n66 n63)
  have pins := Work.restored_pins h.live.pins (fun r mem _ n63 n66 => kept r mem n66 n63) z0 z1 z2 z3
  have total : ListGuard.total A.n acc.length ≤ A.w.hi := by
    unfold ListGuard.total; split
    · rename_i room
      have bound := A.addresses (acc.length+1) fit room
      have pos := A.a.valid.1
      have mul := Nat.le_mul_of_pos_left (acc.length+1) (show 0 < 2*A.n by change 1 ≤ A.n at pos; omega)
      have child := (A.child_fit sz).2.2
      omega
    · exact hi
  have widths : Bank.Widths A.w z := by
    intro r mem
    by_cases s : r.val=66
    · rw [s,status]; unfold ListGuard.reason; split
      · exact Nat.zero_le _
      · exact (by decide : bits (-4:ℤ) ≤ 10).trans (Work.ten A sz)
    by_cases p : r.val=63
    · rw [p,len]; exact Rank.address_word A.w total
    · rw [kept r mem s p]; exact h.live.widths r mem
  have live : Bank.Live A z := ⟨pkt,pins,widths⟩
  by_cases ok : acc.length < Lcap A.n
  · have box (j : Fin A.n) : Coordinates.Width ((c.x-c.y) j) (A.w.env 0).width := by
      have e := Buffer.difference_width (Buffer.entry_bits A c.x (Cursor.membership c).1 j)
        (Buffer.entry_bits A c.y (Cursor.membership c).2 j)
      exact ⟨e.num.trans wide,e.den.trans wide⟩
    rw [VisitLaw.limit,ite_eq_left ok]
    refine ⟨⟨live,table,Buffer.append h.out ok (row ok) saved box,cp,?_,phase,preserve⟩,?_⟩
    · simpa only [ListGuard.total,ite_eq_left ok,after,VisitLaw.nextAcc,ite_true,List.length_cons] using len
    · simpa only [ListGuard.reason,ite_eq_left ok,Retention.stop] using status
  · rw [VisitLaw.limit,ite_eq_right ok]
    refine ⟨⟨live,table,Buffer.preserve h.out saved,cp,?_,phase,preserve⟩,?_⟩
    · simpa only [ListGuard.total,ite_eq_right ok,after] using len
    · change z 66 = -4; rw [status,ListGuard.reason,ite_eq_right ok]

theorem true_steps (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard=Guard.code) (A : Instance)
    {red} (call : A.callable red) (sz : A.size) (c : Schedule.Cursor A) {acc cash m} (h : Core A c acc cash m)
    (right : m 70=(A.right+c.occurrence.val*(2*A.n):ℕ)) :
    ∃ z k, Steps A.w (BodyText.limit s) m z k ∧ k ≤ 201+(33+24*Buffer.width A)*A.n ∧
      SameOutside (footprint A.w) m z ∧ Returned A c acc cash (VisitLaw.limit A.n acc.length (.ok true)) z := by
  have fit := (A.req.listsFit_of_domain red call.1).2
  have child := A.child_fit sz
  obtain ⟨hi,stride,room⟩ := len_bounds A fit h.out sz
  have wide : 2*Buffer.width A+1 ≤ (A.w.env 0).width := (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (Buffer.encoded_bound A call)) 1).trans (by have := WireFacts.wide A.a sz; omega)
  have box := Cursor.rows (c:=c) h.live.packet
  have raw := Cursor.room c
  have pin := h.live.pins
  obtain ⟨z,k,run,kc,f,pkt,status,len,added,keep,z0,z1,z2,z3⟩ := ListGuard.steps s ad guard
    c.x c.y (Buffer.width A) c.leftAddress (A.right+c.occurrence.val*(2*A.n)) A.output acc.length m h.live.packet
    child.1 child.2.1 (child.1.symm ▸ child.2.2) (A.split sz fit).2.2.2.2.1 (pin 64 (by decide)) (pin 12 (by decide))
    (pin 13 (by decide)) (pin 15 (by decide)) h.len (pin 43 (by decide)) h.live.widths box.1 box.2 h.row.left right
    (pin 62 (by decide)) (pin 40 (by decide)) (pin 41 (by decide)) raw.1 raw.2.2.1 raw.2.1 raw.2.2.2
    (Parked.base_output A).2.2 room hi stride (Work.ten A sz) (Buffer.entry_bits A c.x (Cursor.membership c).1)
    (Buffer.entry_bits A c.y (Cursor.membership c).2) wide
  exact ⟨_,_,run,kc,f.mono (Parked.limit_fit A sz fit _ h.out.cap),
    true_result h fit sz hi f pkt status len added keep z0 z1 z2 z3 wide⟩

theorem steps (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard=Guard.code) (A : Instance)
    {red} (call : A.callable red) (sz : A.size) (c : Schedule.Cursor A) {acc cash m} (h : Core A c acc cash m)
    (right : m 70=(A.right+c.occurrence.val*(2*A.n):ℕ)) (out : Answer Bool)
    (flag : m 3 = Retention.flag out) (status : m 66 = Retention.stop out) :
    ∃ z k, Steps A.w (Image.whenLive (BodyText.limit s)) m z k ∧ k ≤ 202+(33+24*Buffer.width A)*A.n ∧
      SameOutside (footprint A.w) m z ∧ Returned A c acc cash (VisitLaw.limit A.n acc.length out) z := by
  have high := A.w.above
  have reg : 256 < A.w.hi := by have := h.live.packet.room; omega
  by_cases yes : out=.ok true
  · subst out
    obtain ⟨z,k,run,kc,f,ok⟩ := true_steps s ad guard A call sz c h right
    have p := Steps.ifTrue (r:=(3:Reg)) (b:=.skip) (m:=m) (by change 0 < m 3; rw [flag]; decide)
      reg (flag ▸ Rank.address_word A.w (by omega : 1 ≤ A.w.hi)) run
    exact ⟨_,_,p,by omega,f,ok⟩
  · have zero : m 3=0 := by cases out with
                             | error _ => exact flag
                             | ok b => cases b <;> simp_all [Retention.flag]
    have path := Steps.ifFalse (r:=(3:Reg)) (a:=BodyText.limit s) (m:=m) (by change ¬ 0 < m 3; omega)
      reg (zero ▸ Nat.zero_le _) (Steps.skip A.w m)
    have cc := control h
    have tag : (m.update ctl 1) 66=m 66 := by simp [Finsupp.update_apply,show ctl=256 from rfl]
    refine ⟨_,3,path,by omega,(SameOutside.refl _ m).update (by simp [footprint,show ctl=256 from rfl]) _,?_⟩
    cases out with
    | error e => exact ⟨cc,tag.trans status⟩
    | ok b => cases b with
              | false => exact ⟨cc,tag.trans status⟩
              | true => exact False.elim (yes rfl)

end LinftySVP.Layered.Main.Impl.Merge.LimitPass
