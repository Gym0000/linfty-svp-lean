import LinftySVP.Layered.Impl.Build.DeliverRight
import LinftySVP.Layered.Impl.Build.Transitions

/-! Non-root list receive, including both transfers through control cell 256. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build
open Algorithm Structured Model Kit
open private inspect inspectWrites from LinftySVP.Layered.Impl.Build.ReceiveExit
open private Controller.parentLayout Controller.startRight Controller.startMerge from LinftySVP.Layered.Impl.Build.Controller
open private unit_size from LinftySVP.Layered.Impl.Build.Frame

theorem ctl_landed {x : Ctx} {o : Outcome x.a.n} {m : Memory} (h : Landed x (ActiveFrame x) o m) :
    Landed x (ActiveFrame x) o (m.update Main.ctl 1) := by
  have bank : SameOutside tempBank m (m.update Main.ctl 1) := (SameOutside.refl _ _).update (a := Main.ctl) (by decide) 1
  have off (k : ℕ) (hk : k ≠ 256) := SameOutside.update_singleton m Main.ctl 1 k
    (by simpa only [show Main.ctl=256 from rfl,Finset.mem_singleton] using hk)
  cases o with
  | next σ => exact ⟨h.1.bank bank,(off 4 (by decide)).trans h.2⟩
  | done out =>
    have above := x.w.above
    obtain ⟨⟨b,br,top,stop,room,head,words⟩,flag⟩ := h
    exact ⟨⟨(off 0 (by decide)).trans b,(off 1 (by decide)).trans br,(off 2 (by decide)).trans top,
      (off 257 (by decide)).trans stop,room,(off _ (by omega)).trans head,fun i hi => (off _ (by omega)).trans (words i hi)⟩,
      (off 4 (by decide)).trans flag⟩

private theorem budget (x : Ctx) :
    8*(x.common.length+4*x.a.n)+200 ≤ 4*unit x := by
  have h := unit_size x
  rw [x.common_length]
  nlinarith

def RightWord (x : Ctx) (σ : Node x.a.n) := ∀ f fs, σ.ctx = f::fs →
  WordBound x.a (wordsV (reduceCoset x.basis (f.a-f.c)))

theorem nested_receive_words {x : Ctx}
    (σ : Node x.a.n) {m : Memory} (ys : List (Vec x.a.n)) (nested : σ.ctx ≠ [])
    (frame : Frame x σ m) (sup : Except.ok ys ∈ (build x.a.S x.d σ.level σ.c).value.support)
    (back : Back x (answerWords listWords (.ok ys)) m) (listWidth : WordBound x.a (listWords ys))
    (rightWidth : RightWord x σ) :
    ∃ u k, Steps x.w leafReceive m u k ∧ k ≤ 4*unit x+16*(answerWords listWords (.ok ys)).length ∧
      SameOutside (footprint x.w) m u ∧ Landed x (ActiveFrame x) (afterList x σ (.ok ys)) u := by
  obtain ⟨k,c,t,fs⟩ := σ
  cases fs with
  | nil => exact (nested rfl).elim
  | cons f rest =>
    obtain ⟨p,v,side⟩ := f
    let i := rest.length
    let old : Node x.a.n := ⟨k,c,t,⟨p,v,side⟩::rest⟩
    change Frame x old m at frame
    have dep : k+(i+1) = x.k.val := frame.valid.depth
    have live : i+1 ≤ x.k.val := by omega
    have small : k ≤ treeDepth x.a.n := by have := x.k.isLt; omega
    obtain ⟨a,test,fa,dist,flag⟩ := inspect 0 (listWords ys) frame back (Nat.zero_le _)
    have sub : inspectWrites ⊆ tempBank := by decide
    have ba := fa.mono sub
    have clean := frame.bank ba
    have ret := back.bank ba
    have dpos : 0 < a 142 := by
      have h : x.base < x.slot (i+1) := by
        rw [x.slot_succ]; have le : x.base ≤ x.slot i := Nat.le_add_right ..; have pos := x.stride_pos; omega
      change a 142 = ((x.slot (i+1)-x.base : ℕ) : ℤ) at dist
      omega
    have width : bits (a 142) ≤ (x.w.env 0).width := by
      rw [dist]
      apply Merge.Rank.address_word
      have room := x.scalar_room (i := i+1) live
      have high := x.child_room
      change x.slot (i+1)-x.base ≤ _; omega
    obtain ⟨reload,fr,regs⟩ := reload_path clean
    let b := evalBlock Controller.reload a
    have phase := (clean.bank fr).ancestors 0 (by simp [old])
    let bit : ℕ := if side.isSome then 1 else 0
    have oldSide : b (x.slot i+13) = bit := by
      have e := phase.phase
      change b (x.slot ((i+1)-1-0)+13) = (if side.isSome then 1 else 0) at e
      simpa only [Nat.add_one_sub_one,Nat.sub_zero,bit,apply_ite ((↑) : ℕ → ℤ),Nat.cast_one,Nat.cast_zero] using e
    obtain ⟨parent,fp,ready⟩ := parent_layout (listWords ys) regs live small oldSide
      (by unfold bit; split <;> decide) (ret.bank fr)
    let q := evalBlock Controller.parentLayout b
    let goal := afterList x old (.ok ys)
    have fee := budget x
    have baseOwned : tempBank ⊆ footprint x.w := by
      intro n h; apply Finset.mem_union_left; simp [tempBank] at h; simp; omega
    have owns : Main.ctl ∈ footprint x.w := Finset.mem_union_left _ (by decide)
    have arm : ∃ u j, Steps x.w (.ifPos 169 Controller.startMerge Controller.startRight) q u j ∧
        j ≤ 8*(listWords ys).length+8*(x.common.length+4*x.a.n)+68 ∧
        SameOutside (footprint x.w) q u ∧ Landed x (ActiveFrame x) goal u := by
      cases side with
      | none =>
        obtain ⟨u,j,run,paid,writes,out⟩ := left_arm_words k c p v t rest ys listWidth (rightWidth _ _ rfl)
          ((clean.bank fr).bank fp) ((ret.bank fr).bank fp) sup ready
        have e : q 169 = 0 := ready.side
        exact ⟨_,_,Steps.ifFalse (r := (169:Fin 256)) (by change ¬0<q 169; omega) (ctl_lt x)
          (word01 x.w (Or.inl e)) run,by omega,(writes.mono (area_owned x _ live)).update owns 1,ctl_landed out⟩
      | some xs =>
        obtain ⟨u,j,run,paid,writes,out⟩ := right_arm_words k c p v t rest xs ys listWidth
          ((clean.bank fr).bank fp) ((ret.bank fr).bank fp) sup ready
        have e : q 169 = 1 := ready.side
        exact ⟨_,_,Steps.ifTrue (r := (169:Fin 256)) (by change 0<q 169; omega) (ctl_lt x)
          (word01 x.w (Or.inr e)) run,by omega,writes.mono (area_owned x _ (by omega)),out⟩
    obtain ⟨u,j,run,paid,writes,out⟩ := arm
    have nestedRun := reload.seq (parent.seq run)
    have select := Steps.ifTrue (r := (142:Fin 256)) (b := publishPacket) dpos (ctl_lt x) width nestedRun
    have tagged := Steps.ifFalse (r := (144:Fin 256)) (a := publishPacket) (by change ¬0<a 144; omega)
      (ctl_lt x) (word01 x.w (Or.inl (by simpa using flag))) select
    refine ⟨_,_,test.seq tagged,?_,(ba.mono baseOwned).trans ((fr.mono baseOwned).trans
      ((fp.mono baseOwned).trans (writes.update owns 1))),ctl_landed out⟩
    change 13+(1+(1+(29+(17+j)))+2) ≤ 4*unit x+16*((listWords ys).length+1)
    omega

theorem nested_receive {x : Ctx} (nw : NodeWordsBound x.r) (lw : ListWordsBound x.r)
    (σ : Node x.a.n) {m : Memory} (ys : List (Vec x.a.n)) (nested : σ.ctx ≠ [])
    (frame : Frame x σ m) (sup : Except.ok ys ∈ (build x.a.S x.d σ.level σ.c).value.support)
    (back : Back x (answerWords listWords (.ok ys)) m) :
    ∃ u k, Steps x.w leafReceive m u k ∧ k ≤ 4*unit x+16*(answerWords listWords (.ok ys)).length ∧
      SameOutside (footprint x.w) m u ∧ Landed x (ActiveFrame x) (afterList x σ (.ok ys)) u := by
  apply nested_receive_words σ ys nested frame sup back (lw _ _ _ _ frame.valid.node _ sup)
  intro f fs eqn
  have h := frame.valid.frames 0 (by rw [eqn]; simp)
  have atZero : σ.ctx[0]'(by rw [eqn]; simp) = f := by simp [eqn]
  rw [atZero] at h
  obtain ⟨_,_,par,shift,_⟩ := h
  exact nw _ _ _ _ (par.right shift)

end LinftySVP.Layered.Main.Impl.Build
