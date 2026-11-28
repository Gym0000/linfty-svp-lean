import LinftySVP.Layered.Impl.Merge.GuardRound
import LinftySVP.Layered.Impl.Merge.Append

/-! The caller consumes the actual guard packet. Equality spends the final
work token. A full list branches around appendDifference. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.GuardBranches
open Algorithm Structured Kit Model
open Machine (Reg)

abbrev workOps : Ops := [.add 20 20 13,.load 44 20,.const 3 1]
abbrev work := Named.Stmt.ifPos (21:Reg) .skip (block workOps)
abbrev limit := Named.Stmt.ifPos (21:Reg) .skip Machine.appendDifference
def workWrites : Finset ℕ := {3,20,44,ctl}

def live (x fee : ℕ) : ℤ := if fee ≤ x then 1 else 0
def balance (x fee : ℕ) := if fee ≤ x then x-fee else x

private theorem append_suffix (a b c t : Text) :
    Sequence.Equivalent (.seq (.seq a (.seq b c)) t) (.seq a (.seq b (.seq c t))) := by
  intro pc
  simp [Named.Stmt.lower,fragment_seq,Stmt.size,Nat.add_assoc,List.append_assoc]

theorem work_steps {w c : Window} (x fee : ℕ) (old m : Memory) (b : ℕ)
    (read : ResumeGuard.Readback w old c.ptr b ((GuardCallPath.reply false x fee)[0]?.getD 0) m)
    (data : Frame.Stored m (c.ptr+1) (GuardCallPath.reply false x fee)) (oldBalance : old 44 = x)
    (room : c.ptr+3 < w.hi) (width : x.size ≤ (w.env 0).width) :
    ∃ z k, Steps w work m z k ∧ k ≤ 6 ∧ SameOutside workWrites m z ∧
      z 44 = (balance x fee : ℤ) ∧ z 3 = live x fee := by
  have above := c.above
  have bankOK : 256 < w.hi := by omega
  have prev := (read.regs 44 (by decide) (by decide)).trans oldBalance
  by_cases enough : fee ≤ x
  · have eqn : GuardCallPath.reply false x fee = [(0:ℤ),(↑(x-fee:ℕ):ℤ)] := by simp [GuardCallPath.reply,enough]
    have sign : m 21 = 0 := by simpa [eqn] using read.sign
    have val := (eqn ▸ data) 1 (by simp)
    change m (c.ptr+1+1) = (x-fee:ℕ) at val
    have small := (Nat.size_le_size (Nat.sub_le x fee)).trans width
    have difW : bits ((x:ℤ)-fee) ≤ (w.env 0).width := by rw [← Nat.cast_sub enough]; exact small
    have wo : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
    have aw : bits ((c.ptr:ℤ)+1) ≤ (w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using Rank.address_word w (show c.ptr+1 ≤ w.hi by omega)
    have a2 : bits ((c.ptr:ℤ)+1+1) ≤ (w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using Rank.address_word w (show c.ptr+1+1 ≤ w.hi by omega)
    have ad : ((c.ptr:ℤ)+1+1).toNat = c.ptr+1+1 := by omega
    let u := evalBlock workOps m
    let tr : List Mixed.Line := [.small (.add 20 20 13 (c.ptr+1) 1),.word (.load 44 20 (c.ptr+2) (x-fee:ℕ)),.small (.lit 3 1)]
    have word : addressBits (x-fee) ≤ _ := small
    have ok : Mixed.valid w workWrites tr m := by
      simp (disch := omega) [tr,Mixed.valid,Mixed.Line.legal,Mixed.Line.put,Words.Instruction.legal,Words.Instruction.put,
        Words.Instruction.dest,Words.Instruction.value,Signed.Line.allowed,Signed.Line.dest,Signed.Line.put,Signed.Line.value,
        Finsupp.update_apply,workWrites,read.one,read.address,word,val,show c.ptr+2 = c.ptr+1+1 by omega] <;>
        (repeat' apply And.intro) <;> first | assumption | rfl | omega | ((repeat' split) <;> first | omega | assumption)
    obtain ⟨safe,wrote,e⟩ := Mixed.trace bankOK ok
    change u = _ at e
    have branch := Steps.ifFalse (r := (21:Reg)) (a := .skip) (m := m) (by change ¬ 0 < m 21; omega)
      bankOK (by change bits (m 21) ≤ _; rw [sign]; exact Nat.zero_le _) (Steps.block workOps safe)
    refine ⟨_,6,branch,le_rfl,(evalBlock_frame wrote).update (by decide) 1,?_⟩
    change (u.update ctl 1) 44 = _ ∧ (u.update ctl 1) 3 = _
    rw [e]; simp [tr,live,balance,enough,Mixed.replay,Mixed.Line.put,Signed.Line.put,Signed.Line.value,Signed.Line.dest,
      Words.Instruction.put,Words.Instruction.value,Words.Instruction.dest,Finsupp.update_apply,show ctl=256 from rfl]
  · have eqn : GuardCallPath.reply false x fee = [-5] := by simp [GuardCallPath.reply,enough]
    have sign : m 21 = 5 := by simpa [eqn] using read.sign
    have small : bits (5:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 5 ≤ w.hi)
    exact ⟨m,1,Steps.ifTrue (r := (21:Reg)) (by change 0 < m 21; omega) bankOK (sign ▸ small) (Steps.skip w m),
      by decide,SameOutside.refl _ m,by simpa [balance,enough] using prev,by simpa [live,enough] using read.flag⟩

/-- The code sequence here is the frozen site's full prepare/call/receive. -/
theorem work_call (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard = Guard.code)
    {a : Input} {w c : Window} {j d xs ys} (x fee : ℕ) (m : Memory)
    (data : PacketData w (Request.merge (a := a) d j xs ys).payload m)
    (top : c.hi = w.hi) (wid : c.width = w.width) (slot : c.ptr+4 ≤ c.hi)
    (park : Frame.start (.merge (a := a) d j xs ys) w+31 ≤ c.ptr-1)
    (child : m 64 = c.ptr) (zero : m 12 = 0) (one : m 13 = 1) (three : m 15 = 3)
    (budget : m 44 = x) (amount : m 25 = fee)
    (wx : x.size ≤ (w.env 0).width) (wy : fee.size ≤ (w.env 0).width) (ten : 10 ≤ (w.env 0).width)
    (bounds : ∀ r ∈ Machine.savedRegs, bits (m r.val) ≤ (w.env 0).width) :
    let b := Frame.start (.merge (a := a) d j xs ys) w
    ∃ z k, Steps w (.seq prepareMergeBudget (.seq (s.call .mergeBudget (s.part .guard)) receiveMergeBudget)) m z k ∧
      k ≤ 195 ∧ SameOutside (GuardRound.writes c b ∪ workWrites) m z ∧
      PacketData w (Request.merge (a := a) d j xs ys).payload z ∧
      z 3 = live x fee ∧ z 44 = (balance x fee : ℕ) ∧
      z 66 = (GuardCallPath.reply false x fee)[0]?.getD 0 ∧
      (∀ r ∈ Machine.savedRegs, r.val ≠ 66 → r.val ≠ 44 → z r.val = m r.val) ∧
      z 12 = 0 ∧ z 13 = 1 ∧ z 14 = 2 ∧ z 15 = 3 := by
  let p := Request.merge (a := a) d j xs ys
  let b := Frame.start p w
  obtain ⟨u,i,first,ic,f,read,upper,words⟩ := GuardRound.steps s ad guard (w := w) (c := c) false x fee
    p.payload.length m data.base data.brkReg (data.top.trans (congrArg Nat.cast top.symm)) data.head
    child zero one three budget amount park top wid slot wx wy ten bounds
  obtain ⟨z,k,post,kc,g,left,flag⟩ := work_steps x fee m u b read words budget (by omega) wx
  have full := Sequence.transport (append_suffix _ _ _ work) (first.seq post)
  have leftOf (a : ℕ) (hh : w.ptr ≤ a) (le : a < b) : z a = m a :=
    (g a (by have low := w.above; simp only [workWrites,Finset.mem_insert,Finset.mem_singleton,not_or,show ctl=256 from rfl]; omega)).trans
      (GuardRound.parked f (by have low := w.above; omega) (by change b+31 ≤ _ at park; omega) (.inl le))
  have pkt : PacketData w p.payload z := by
    refine ⟨(g 0 (by decide)).trans read.base,(g 1 (by decide)).trans read.br,
      (g 2 (by decide)).trans (upper.trans (congrArg Nat.cast top)),(g 257 (by decide)).trans read.endAddr,
      data.room,(leftOf _ le_rfl (by dsimp [b,Frame.start]; omega)).trans data.head,?_⟩
    intro i hi; exact (leftOf _ (by omega) (by dsimp [b,Frame.start]; omega)).trans (data.word i hi)
  refine ⟨_,_,full,by omega,(f.mono Finset.subset_union_left).trans (g.mono Finset.subset_union_right),pkt,flag,left,
    (g 66 (by decide)).trans read.status,?_,(g 12 (by decide)).trans read.zero,(g 13 (by decide)).trans read.one,
    (g 14 (by decide)).trans read.two,(g 15 (by decide)).trans read.three⟩
  intro r hr ne n44
  have inRange : 40 ≤ r.val ∧ r.val < 71 := by
    have sub : (Machine.savedRegs.map Fin.val).toFinset ⊆ Finset.Ico 40 71 := by decide
    exact Finset.mem_Ico.mp (sub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩)))
  exact (g r.val (by simp [workWrites,show ctl=256 from rfl]; omega)).trans (read.regs r hr ne)

end LinftySVP.Layered.Main.Impl.Merge.GuardBranches
