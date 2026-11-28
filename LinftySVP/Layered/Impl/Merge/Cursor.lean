import LinftySVP.Layered.Impl.Merge.Finish
import LinftySVP.Layered.Impl.Merge.Buffer
import LinftySVP.Layered.Impl.Merge.Next

/-! Data carried between report reservations. The left cursor names a
particular wire occurrence. The cached count and current rank name a
particular right ID in catalogue order. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Cursor
open Algorithm Structured Kit Model Schedule
open Machine (Reg)

structure Carry (A : Instance) (acc : List (Vec A.n)) (money : ℕ) (m : Memory) : Prop where
  live : Bank.Live A m
  table : A.table m
  retained : Buffer.Stored A acc m
  money : m 44 = money
  len : m 63 = acc.length
  phase : m 65 = 0
  status : m 66 = 0

structure Row (A : Instance) (c : Schedule.Cursor A) (m : Memory) : Prop where
  left : m 55 = (c.leftAddress : ℕ)
  leftCount : m 56 = (c.tail.length+1 : ℕ)
  key : m 67 = ((Key.OfRow true A.R c.x).code.val : ℕ)
  reports : m 68 = ((A.idsFor c.x).length : ℕ)
  rank : m 69 = c.rank

structure Ready (A : Instance) (c : Schedule.Cursor A) (acc : List (Vec A.n)) (money : ℕ) (m : Memory) : Prop where
  carry : Carry A acc money m
  row : Row A c m
  active : m 4 = 1

structure Closed (A : Instance) (acc : List (Vec A.n)) (stop : Option Stop) (m : Memory) : Prop where
  packet : PacketData A.w A.req.payload m
  pins : Bank.Pins A m
  stored : Buffer.Stored A acc m
  count : m 63 = acc.length
  guard : m 4 = 0
  done : m 5 = 0
  status : m 66 = (match stop with | none => 0 | some e => -((e.ctorIdx+1:ℕ):ℤ))

theorem rows {A : Instance} {c : Schedule.Cursor A} {m} (h : PacketData A.w A.req.payload m) :
    Key.Row m c.leftAddress c.x ∧
      Key.Row m (A.right+c.occurrence.val*(2*A.n)) c.y := by
  have lhs := Buffer.left_rows A h c.before (c.x::c.tail) c.split 0
  exact ⟨by simpa [Schedule.Cursor.leftAddress] using lhs,
    by
      change Key.Row m (A.right+c.occurrence.val*(2*A.n)) A.ys[c.occurrence.val]
      rw [Nat.mul_comm c.occurrence.val]
      exact (Key.packet_rows h).2 c.occurrence⟩

theorem room {A : Instance} (c : Schedule.Cursor A) :
    A.w.ptr ≤ c.leftAddress ∧ c.leftAddress+2*A.n ≤ A.b ∧
      A.w.ptr ≤ A.right+c.occurrence.val*(2*A.n) ∧ A.right+c.occurrence.val*(2*A.n)+2*A.n ≤ A.b := by
  have left : A.w.ptr ≤ A.left := by unfold Instance.left Empty.leftAddr; omega
  have gap : A.left+2*A.n*A.xs.length ≤ A.right := by
    unfold Instance.left Instance.right Empty.rightAddr; rw [Nat.mul_comm A.n 2]; omega
  have rightEnd : A.right+2*A.n*A.ys.length = A.b := IndexFromPacket.data_end ..
  have pre : c.before.length+1 ≤ A.xs.length := by rw [c.split]; simp
  have px := Nat.mul_le_mul_left (2*A.n) pre
  rw [Nat.mul_succ] at px
  have sub := Nat.mul_le_mul_right (2*A.n) c.occurrence.isLt
  change (c.occurrence.val+1)*(2*A.n) ≤ A.ys.length*(2*A.n) at sub
  rw [Nat.succ_mul,Nat.mul_comm A.ys.length] at sub
  dsimp only [Schedule.Cursor.leftAddress]; omega

theorem membership {A : Instance} (c : Schedule.Cursor A) : c.x ∈ A.xs++A.ys ∧ c.y ∈ A.xs++A.ys :=
  ⟨List.mem_append_left _ c.member,List.mem_append_right _ (List.getElem_mem c.occurrence.isLt)⟩

/-- Exact output words on a normal or interrupted while exit. -/
def answer {n : ℕ} (stop : Option Stop) (acc : List (Vec n)) : Answer (List (Vec n)) :=
  match stop with | some e => .error e | none => .ok acc.reverse

abbrev finishWords {n} (stop : Option Stop) (acc : List (Vec n)) := answerWords listWords (answer stop acc)

theorem finish {A : Instance} (m : Memory) (acc : List (Vec A.n)) (stop : Option Stop)
    (sz : A.size) (fit : A.ys.length ≤ Lcap A.n) (out : Closed A acc stop m) :
    ∃ z k, Steps A.w Machine.finish m z k ∧ k ≤ 8*(Buffer.words acc).length+20 ∧
      SameOutside (footprint A.w) m z ∧ PacketData A.w (finishWords stop acc) z := by
  have split := A.split sz fit
  have child := A.child_fit sz
  have space := A.addresses acc.length fit out.stored.cap
  have hi := A.w.above
  have dest : A.w.ptr+3 ≤ A.output := by
    have front := out.packet.room
    dsimp [Instance.output,Instance.ids,Instance.offsets,Instance.base,Instance.b,Frame.start]; omega
  cases stop with
  | some e =>
    obtain ⟨z,k,path,kc,f,ret⟩ := Finish.error_steps e
      (Finish.Start.mk out.packet.base out.packet.brkReg out.packet.top out.done (out.pins 12 (by decide))
        (out.pins 13 (by decide)) out.status) (by omega)
    exact ⟨_,_,path,by omega,f,ret⟩
  | none =>
    have p := out.pins
    have dn : 0 < 2*A.n := by have : 1 ≤ A.n := A.a.valid.1; omega
    have bound : acc.length ≤ A.w.hi := by have := Nat.le_mul_of_pos_right acc.length dn; rw [Nat.mul_comm] at this; omega
    have r : A.output+acc.length*(2*A.n) ≤ A.w.hi := by rw [Nat.mul_comm acc.length]; omega
    obtain ⟨z,k,path,kc,f,data⟩ := Finish.ok_steps (Buffer.words acc) A.output acc.length (2*A.n) (Buffer.length acc)
      (Finish.Start.mk out.packet.base out.packet.brkReg out.packet.top out.done (p 12 (by decide))
        (p 13 (by decide)) out.status) (p 62 (by decide)) out.count (p 41 (by decide)) (p 14 (by decide))
      out.stored.memory out.stored.bounded dest r bound split.2.2.2.2.2.1.2.2.2.2.2
    refine ⟨_,_,path,kc,f,?_⟩
    simpa only [finishWords,answer,answerWords,listWords,List.length_reverse,Buffer.words] using data

end LinftySVP.Layered.Main.Impl.Merge.Cursor
