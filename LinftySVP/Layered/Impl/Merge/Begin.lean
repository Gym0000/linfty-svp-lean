import LinftySVP.Layered.Impl.Merge.NonemptyStart

/-! Nonempty route through both probes in the actual start Part. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Begin
open Algorithm Structured Kit Model
set_option maxRecDepth 8192
open private Empty.probeLeft Empty.probeRight Empty.bankWrites from LinftySVP.Layered.Impl.Merge.Empty

theorem steps {a : Input} {w d j xs ys red} (m : Memory)
    (data : PacketData w (Request.merge (a := a) d j xs ys).payload m)
    (sz : sized w a 5 (Request.merge (a := a) d j xs ys).payload)
    (call : MergeAt red a d j xs ys) (width : (Request.merge (a := a) d j xs ys).widthOK)
    (left : xs ≠ []) (right : ys ≠ []) :
    ∃ z k, Steps w mergeStart m z k ∧ k ≤ 19+NonemptyStart.bound a j ∧
      SameOutside (footprint w) m z ∧ NonemptyStart.Output a w d j xs ys z := by
  have l := Empty.packet_layout data
  obtain ⟨pre,f,s,n,x,addr⟩ := Empty.probeLeft l
  let u := evalBlock Machine.probeLeft m
  have high := w.above
  have rd : 256 < Empty.rightAddr w a.n xs.length := by unfold Empty.rightAddr Empty.leftAddr; omega
  have atR := (f _ (by simp [Empty.bankWrites]; omega : Empty.rightAddr w a.n xs.length ∉ Empty.bankWrites)).trans l.right
  obtain ⟨second,g,sg,r⟩ := Empty.probeRight (u := u) s n x addr atR l.room l.positive
  let v := evalBlock Machine.probeRight u
  have frame := f.trans g
  have kept (i : ℕ) (le : 256 < i) := frame i (by simp [Empty.bankWrites]; omega)
  have d' : PacketData w (Request.merge (a := a) d j xs ys).payload v :=
    ⟨sg.base,sg.breakReg,sg.top,(kept 257 (by decide)).trans data.brk,data.room,(kept w.ptr (by omega)).trans data.head,
      fun i hi => (kept _ (by omega)).trans (data.word i hi)⟩
  obtain ⟨z,k,init,bnd,body,state⟩ := NonemptyStart.steps v d' sz call width
  have low := l.positive
  have size := l.room
  have lx := Nat.le_mul_of_pos_left xs.length (show 0 < a.n*2 by omega)
  have ry := Nat.le_mul_of_pos_left ys.length (show 0 < 2*a.n by omega)
  have inside : 256 < w.hi := by omega
  have lBound : xs.length ≤ w.hi := by unfold Empty.rightAddr at size; omega
  have rBound : ys.length ≤ w.hi := by omega
  have ar := Steps.ifTrue (r := (58:Machine.Reg)) (b := block Machine.emptyReply) (m := v)
    (by change 0 < v 58; rw [r]; exact_mod_cast List.length_pos_iff.mpr right) inside (r ▸ Rank.address_word w rBound) init
  have al := Steps.ifTrue (r := (56:Machine.Reg)) (b := block Machine.emptyReply) (m := u)
    (by change 0 < u 56; rw [x]; exact_mod_cast List.length_pos_iff.mpr left) inside (x ▸ Rank.address_word w lBound)
    (second.seq ar)
  have outside : Empty.bankWrites ⊆ footprint w := (by decide : Finset.range 257 ⊆ Finset.range 258).trans Finset.subset_union_left
  have bank : StartBank.writes ⊆ footprint w := (by decide : StartBank.writes ⊆ Finset.range 258).trans Finset.subset_union_left
  exact ⟨_,_,pre.seq al,by omega,(frame.mono outside).trans (body.mono bank),state⟩

end LinftySVP.Layered.Main.Impl.Merge.Begin
