import LinftySVP.Layered.Impl.Merge.GuardBranches

/-! The limit site's actual return either stops before the first output
write, or appends exactly the current physical pair. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.ListGuard
open Algorithm Structured Kit Model
open Machine (Reg)
open private GuardBranches.append_suffix from LinftySVP.Layered.Impl.Merge.GuardBranches

def total (n len : ℕ) := if len < Lcap n then len+1 else len
def reason (n len : ℕ) : ℤ := if len < Lcap n then 0 else -4

private theorem reg_range {r : Reg} (h : r ∈ Machine.savedRegs) : 40 ≤ r.val ∧ r.val < 71 :=
  Finset.mem_Ico.mp ((by decide : (Machine.savedRegs.map Fin.val).toFinset ⊆ Finset.Ico 40 71)
    (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,h,rfl⟩)))

theorem steps (s : Image) (ad : Adapters.Installed s) (guard : s.part .guard = Guard.code)
    {a : Input} {w c : Window} {d level xs ys} (x y : Vec a.n) (B p q out len : ℕ) (m : Memory)
    (data : PacketData w (Request.merge (a := a) d level xs ys).payload m)
    (hi : c.hi = w.hi) (wid : c.width = w.width) (slot : c.ptr+4 ≤ c.hi)
    (park : Frame.start (.merge (a := a) d level xs ys) w+31 ≤ c.ptr-1)
    (child : m 64 = c.ptr) (zero : m 12 = 0) (one : m 13 = 1) (three : m 15 = 3)
    (count : m 63 = len) (cap : m 43 = (Lcap a.n : ℕ)) (bounds : ∀ r ∈ Machine.savedRegs, bits (m r.val) ≤ (w.env 0).width)
    (left : Key.Row m p x) (right : Key.Row m q y) (xp : m 55 = p) (yp : m 70 = q)
    (output : m 62 = out) (dim : m 40 = a.n) (stride : m 41 = (2*a.n : ℕ))
    (px : w.ptr ≤ p) (py : w.ptr ≤ q)
    (pEnd : p+2*a.n ≤ Frame.start (.merge (a := a) d level xs ys) w)
    (qEnd : q+2*a.n ≤ Frame.start (.merge (a := a) d level xs ys) w)
    (apart : Frame.start (.merge (a := a) d level xs ys) w+31 ≤ out)
    (space : len < Lcap a.n → out+len*(2*a.n)+2*a.n ≤ c.ptr-1)
    (lenFit : len ≤ w.hi) (strideFit : 2*a.n ≤ w.hi) (ten : 10 ≤ (w.env 0).width)
    (bx : ∀ i, Coordinates.Width (x i) B) (by' : ∀ i, Coordinates.Width (y i) B)
    (wide : 2*B+1 ≤ (w.env 0).width) :
    let b := Frame.start (.merge (a := a) d level xs ys) w
    let dest := out+len*(2*a.n)
    let touches := GuardRound.writes c b ∪ insert 63 (Difference.writes dest a.n)
    ∃ z k, Steps w (.seq prepareMergeLimit (.seq (s.call .mergeLimit (s.part .guard)) receiveMergeLimit)) m z k ∧
      k ≤ 201+(33+24*B)*a.n ∧ SameOutside touches m z ∧
      PacketData w (Request.merge (a := a) d level xs ys).payload z ∧ z 66 = reason a.n len ∧ z 63 = (total a.n len : ℕ) ∧
      (len < Lcap a.n → Key.Row z dest (x-y)) ∧
      (∀ r ∈ Machine.savedRegs, r.val ≠ 66 → r.val ≠ 63 → z r.val = m r.val) ∧
      z 12 = 0 ∧ z 13 = 1 ∧ z 14 = 2 ∧ z 15 = 3 := by
  let req := Request.merge (a := a) d level xs ys
  let b := Frame.start req w
  let dest := out+len*(2*a.n)
  let extra := insert 63 (Difference.writes dest a.n)
  have above := w.above
  have wx : len.size ≤ (w.env 0).width := by
    have h : bits (m 63) ≤ (w.env 0).width := bounds 63 (by decide)
    rw [count] at h; exact h
  have wy : (Lcap a.n).size ≤ (w.env 0).width := by
    have h : bits (m 43) ≤ (w.env 0).width := bounds 43 (by decide)
    rw [cap] at h; exact h
  obtain ⟨u,i,first,ic,f,read,uTop,words⟩ := GuardRound.steps s ad guard (w := w) (c := c) true len (Lcap a.n)
    req.payload.length m data.base data.brkReg (data.top.trans (congrArg Nat.cast hi.symm)) data.head
    child zero one three count cap park hi wid slot wx wy ten bounds
  have ref : (GuardCallPath.reply true len (Lcap a.n))[0]?.getD 0 = reason a.n len := by
    by_cases h : len < Lcap a.n <;> simp [GuardCallPath.reply,reason,h]
  have sign : u 21 = -reason a.n len := by rw [read.sign,ref]
  have inputCell (i : ℕ) (low : w.ptr ≤ i) (stop : i < b) : u i = m i :=
    GuardRound.parked f (by omega) (by change b+31 ≤ _ at park; omega) (.inl stop)
  have preserved : PacketData w req.payload u :=
    ⟨read.base,read.br,uTop.trans (congrArg Nat.cast hi),read.endAddr,data.room,
      (inputCell _ le_rfl (by dsimp [b,Frame.start]; omega)).trans data.head,
      fun i lt => (inputCell _ (by omega) (by dsimp [b,Frame.start]; omega)).trans (data.word i lt)⟩
  have reg : ctl < w.hi := by have := data.room; change 256 < _; omega
  have cnt := (read.regs 63 (by decide) (by decide)).trans count
  have last : ∃ z k, Steps w GuardBranches.limit u z k ∧ k ≤ (33+24*B)*a.n+12 ∧ SameOutside extra u z ∧
      z 63 = (total a.n len : ℕ) ∧ (len < Lcap a.n → Key.Row z dest (x-y)) := by
    by_cases ok : len < Lcap a.n
    · have flag : u 21 = 0 := by simpa [reason,ok] using sign
      have row {v : Vec a.n} {addr} (st : Key.Row m addr v) (lo : w.ptr ≤ addr) (cap : addr+2*a.n ≤ b) :
          Key.Row u addr v := fun j => by
        have vj := j.isLt
        exact ⟨(inputCell _ (by omega) (by omega)).trans (st j).num,(inputCell _ (by omega) (by omega)).trans (st j).den⟩
      obtain ⟨v,k,emit,kc,fr,result,done⟩ := Difference.steps x y B p q out len (row left px pEnd) (row right py qEnd)
        ((read.regs 55 (by decide) (by decide)).trans xp) ((read.regs 70 (by decide) (by decide)).trans yp)
        ((read.regs 62 (by decide) (by decide)).trans output) ((read.regs 40 (by decide) (by decide)).trans dim)
        ((read.regs 41 (by decide) (by decide)).trans stride) cnt read.zero read.one (by omega) (by omega)
        (by change b+31 ≤ out at apart; change p+2*a.n ≤ b at pEnd; omega)
        (by change b+31 ≤ out at apart; change q+2*a.n ≤ b at qEnd; omega)
        ((space ok).trans (by omega)) lenFit bx by' wide
      have path := Steps.ifFalse (r := (21:Reg)) (a := .skip) (m := u) (by change ¬ 0 < u 21; omega)
        reg (flag ▸ Nat.zero_le _) emit
      have dh : 257 < dest := by change b+31 ≤ out at apart; dsimp [b,Frame.start,dest] at *; omega
      refine ⟨_,_,path,by omega,fr.update (by simp [extra,Difference.writes,Difference.scratch]) 1,?_,?_⟩
      · simpa [show ctl=256 from rfl,Finsupp.update_apply,total,ok] using result
      · intro _ j
        have atNum : dest+2*j.val ≠ 256 := by omega
        have atDen : dest+2*j.val+1 ≠ 256 := by omega
        exact ⟨by simpa [Finsupp.update_apply,show ctl=256 from rfl,atNum] using (done j).num,
          by simpa [Finsupp.update_apply,show ctl=256 from rfl,atDen] using (done j).den⟩
    · have flag : u 21 = 4 := by simpa [reason,ok] using sign
      have live : bits (u 21) ≤ (w.env 0).width := flag ▸ (by decide : bits (4:ℤ) ≤ 10).trans ten
      exact ⟨_,1,Steps.ifTrue (r := (21:Reg)) (m := u) (by change 0 < u 21; omega) reg live (Steps.skip w u),by omega,
        SameOutside.refl _ _,by simpa [total,ok] using cnt,fun h => False.elim (ok h)⟩
  obtain ⟨z,k,last,kc,g,cn,row⟩ := last
  have dh : b ≤ dest := by change b+31 ≤ out at apart; dsimp [dest]; omega
  have aboveB : w.ptr < b := by dsimp [b,Frame.start]; omega
  have rawHigh (i : ℕ) (lo : w.ptr ≤ i) (stop : i < b) := g i (by
    simp only [extra,Difference.writes,Difference.scratch,Coordinates.cells,GCD.scratch,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,cellRange,Finset.mem_Ico,not_or,show ctl=256 from rfl]; omega)
  have small (i : ℕ) (lo : i < 100) (ne : i ≠ 63) := g i (by
    simp only [extra,Difference.writes,Difference.scratch,Coordinates.cells,GCD.scratch,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,cellRange,Finset.mem_Ico,not_or,show ctl=256 from rfl]; omega)
  have brkCell :=  g 257 (by
    simp only [extra,Difference.writes,Difference.scratch,Coordinates.cells,GCD.scratch,Finset.mem_union,Finset.mem_insert,
      Finset.mem_singleton,cellRange,Finset.mem_Ico,not_or,show ctl=256 from rfl]; omega)
  have pkt : PacketData w req.payload z := ⟨(small 0 (by decide) (by decide)).trans preserved.base,
    (small 1 (by decide) (by decide)).trans preserved.brkReg,(small 2 (by decide) (by decide)).trans preserved.top,
    brkCell.trans preserved.brk,preserved.room,(rawHigh _ le_rfl aboveB).trans preserved.head,fun j hj =>
      (rawHigh _ (by omega) (by dsimp [b,Frame.start]; omega)).trans (preserved.word j hj)⟩
  have eqn : Sequence.Equivalent (.seq (GuardRound.prefixText s true) GuardBranches.limit)
      (.seq prepareMergeLimit (.seq (s.call .mergeLimit (s.part .guard)) receiveMergeLimit)) := by
    exact GuardBranches.append_suffix prepareMergeLimit (s.call .mergeLimit (s.part .guard))
      (block Machine.resume) GuardBranches.limit
  exact ⟨_,_,Sequence.transport eqn (first.seq last),by omega,(f.mono Finset.subset_union_left).trans (g.mono Finset.subset_union_right),
    pkt,(small 66 (by decide) (by decide)).trans (read.status.trans ref),cn,row,
    fun r hr ne n63 => (small _ (by have := reg_range hr; omega) n63).trans (read.regs r hr ne),
    (small 12 (by decide) (by decide)).trans read.zero,(small 13 (by decide) (by decide)).trans read.one,
    (small 14 (by decide) (by decide)).trans read.two,(small 15 (by decide) (by decide)).trans read.three⟩

end LinftySVP.Layered.Main.Impl.Merge.ListGuard
