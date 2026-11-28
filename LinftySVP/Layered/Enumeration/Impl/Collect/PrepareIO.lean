import LinftySVP.Layered.Enumeration.Impl.Collect.Delivery
import LinftySVP.Layered.Enumeration.Impl.Collect.Prepare
import LinftySVP.Layered.Impl.Basic.Call

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf
open Main.Impl.Leaf.Copy (Stored)

set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

private def stageRegs (ret : ℕ) : Finset ℕ := {7,8,117,143,144,145,146,147,ret}

private def stagePre : Ops :=
  [.add 7 110 4, .const 8 0, .store 110 0, .add 143 0 6]

private def stagePost : Ops :=
  [.sub 117 116 114, .sub 144 117 143, .add 145 7 4, .add 146 145 144, .add 147 144 114]

private theorem stageLayout_io {W : Window} {m : Memory} {b bn n endAt xAt : ℕ}
    (lo : 257 < b) (old : b+2+bn+2*n+2*n ≤ endAt) (proposal : xAt = b+2+bn+2*n)
    (hi : endAt+2+bn+2*n ≤ W.hi)
    (base : m 0 = b) (last : m 110 = endAt) (x : m 116 = xAt) (len : m 114 = (2*n : ℕ))
    (one : m 4 = 1) (two : m 6 = 2) :
    Path W (stageRegs endAt) (block prepareLayout) m 9
      (fun u => u 7 = (endAt+1 : ℕ) ∧ u 8 = 0 ∧ u endAt = b ∧ u 143 = (b+2 : ℕ) ∧
        u 144 = bn ∧ u 145 = (endAt+2 : ℕ) ∧ u 146 = (endAt+2+bn : ℕ) ∧ u 147 = (bn+2*n : ℕ)) := by
  have hne (r : ℕ) (hr : r ≤ 257) : r ≠ endAt := by omega
  have preSafe : safeBlock W stagePre m := by
    collect_eval [stagePre,base,last,one,two,Nat.zero_le _,hne,Nat.reduceLeDiff]
  have preWr : writesIn (stageRegs endAt) stagePre m := by collect_eval [stagePre,stageRegs,last]
  generalize ht : evalBlock stagePre m = t
  have preFrame : SameOutside (stageRegs endAt) m t := ht ▸ evalBlock_frame preWr
  have t7 : t 7 = (endAt+1 : ℕ) := by rw [← ht]; collect_eval [stagePre,base,last,one,two,hne,Nat.reduceLeDiff]
  have t8 : t 8 = 0 := by rw [← ht]; collect_eval [stagePre,base,last,one,two,hne,Nat.reduceLeDiff]
  have tEnd : t endAt = b := by rw [← ht]; collect_eval [stagePre,base,last,one,two,hne,Nat.reduceLeDiff]
  have t143 : t 143 = (b+2 : ℕ) := by rw [← ht]; collect_eval [stagePre,base,last,one,two,hne,Nat.reduceLeDiff]
  have t4 : t 4 = 1 := (preFrame 4 (by simp [stageRegs]; omega)).trans one
  have t114 : t 114 = (2*n : ℕ) := (preFrame 114 (by simp [stageRegs]; omega)).trans len
  have t116 : t 116 = xAt := (preFrame 116 (by simp [stageRegs]; omega)).trans x
  have e117 : (xAt : ℤ) - (2*n : ℕ) = ((b+2+bn : ℕ) : ℤ) := by push_cast; omega
  have e144 : ((b+2+bn : ℕ) : ℤ) - ((b+2 : ℕ) : ℤ) = bn := by push_cast; omega
  have e145 : ((endAt+1 : ℕ) : ℤ) + 1 = ((endAt+2 : ℕ) : ℤ) := by push_cast; omega
  have e146 : ((endAt+2 : ℕ) : ℤ) + bn = ((endAt+2+bn : ℕ) : ℤ) := by push_cast; omega
  have e147 : (bn : ℤ) + (2*n : ℕ) = ((bn+2*n : ℕ) : ℤ) := by push_cast; omega
  have postSafe : safeBlock W stagePost t := by
    collect_eval [stagePost,t7,t143,t4,t114,t116,e117,e144,e145,e146,e147]
  have postWr : writesIn ({117,144,145,146,147} : Finset ℕ) stagePost t := by collect_eval [stagePost]
  let u := evalBlock stagePost t
  have postOnly := evalBlock_frame postWr
  have run : Steps W (block prepareLayout) m u 9 := by
    have eq : prepareLayout = stagePre ++ stagePost := rfl
    rw [eq]; have h := block_append_step preSafe (ht.symm ▸ postSafe); rwa [ht] at h
  refine ⟨u,9,run,le_rfl,preFrame.trans (postOnly.mono (by intro i h; simp [stageRegs] at h ⊢; omega)),
    (postOnly 7 (by decide)).trans t7,(postOnly 8 (by decide)).trans t8,
    (postOnly endAt (by simp; omega)).trans tEnd,(postOnly 143 (by decide)).trans t143,
    ?_,?_,?_,?_⟩
  all_goals collect_eval [u,stagePost,t7,t143,t4,t114,t116,e117,e144,e145,e146,e147]

private def childHeadWrites (b : ℕ) : Finset ℕ := {b,148,257}

private theorem setChildHeader {W w c : Window} {m : Memory} {xs : List ℤ}
    (top : c.hi = w.hi) (high : w.hi ≤ W.hi) (room : c.ptr+xs.length+1 ≤ c.hi)
    (one : m 4 = 1) (brk : m 1 = 257) (r2 : m 2 = w.hi)
    (dst : m 7 = c.ptr) (size : m 147 = xs.length) (read : Stored m (c.ptr+1) xs) :
    ∃ u, Steps W (block prepareHead) m u 4 ∧ SameOutside (childHeadWrites c.ptr) m u ∧
      PacketData c xs (u.update 0 c.ptr) := by
  have above := c.above
  have hne (r : ℕ) (hr : r ≤ 257) : r ≠ c.ptr := by omega
  have safe : safeBlock W prepareHead m := by
    collect_eval [prepareHead,one,brk,dst,size,hne,Nat.reduceLeDiff]
  have wr : writesIn (childHeadWrites c.ptr) prepareHead m := by
    collect_eval [prepareHead,childHeadWrites,one,brk,dst,size,hne,Nat.reduceLeDiff]
  let u := evalBlock prepareHead m
  have frame := evalBlock_frame wr
  refine ⟨u,Steps.block _ safe,frame,⟨by simp,
    by simpa only [Finsupp.update_apply,ite_eq_right (by decide : 1 ≠ 0)] using
      (frame 1 (by simp [childHeadWrites]; omega)).trans brk,
    by rw [top]; simpa only [Finsupp.update_apply,ite_eq_right (by decide : 2 ≠ 0)] using
      (frame 2 (by simp [childHeadWrites]; omega)).trans r2,
    by collect_eval [u,prepareHead,one,brk,dst,size,hne,Nat.reduceLeDiff],room,
    by collect_eval [u,prepareHead,one,brk,dst,size,hne,Nat.reduceLeDiff],
    fun i il => by
      simp only [Finsupp.update_apply,ite_eq_right (show c.ptr+1+i ≠ 0 by omega)]
      exact (frame _ (by simp [childHeadWrites]; omega)).trans (read i il)⟩⟩

private theorem copyCoordinateCore {W w c : Window} {u : Memory}
    {ep bn n src : ℕ} {parent xs ys : List ℤ}
    (gl : w.hi ≤ W.hi)
    (cAt : c.ptr = ep + 1) (cHi : c.hi = w.hi)
    (hEp : ep = w.ptr + parent.length + 1)
    (hBn : xs.length = bn) (hYn : ys.length = 2 * n)
    (hSrc : src = w.ptr + 2 + bn + 2 * n)
    (hOld : w.ptr + 2 + bn + 2 * n + 2 * n ≤ ep)
    (hRoom : ep + 2 + bn + 2 * n ≤ w.hi)
    (r0 : u 0 = w.ptr) (r1 : u 1 = 257) (r2 : u 2 = w.hi)
    (r4 : u 4 = 1) (r5 : u 5 = 0) (r6 : u 6 = 2)
    (r110 : u 110 = ep) (r114 : u 114 = (2 * n : ℕ)) (r116 : u 116 = src)
    (parentWords : Stored u w.ptr ((parent.length : ℤ) :: parent))
    (xRead : Stored u (w.ptr + 2) xs) (yRead : Stored u src ys)
    (xW : ∀ z ∈ xs, bits z ≤ (W.env 0).width)
    (yW : ∀ z ∈ ys, bits z ≤ (W.env 0).width) :
    Path W (footprint w)
      (.seq (block prepareLayout) (.seq (copyFrom 143 145 144)
        (.seq (copyFrom 116 146 114) (block prepareHead)))) u
      (8 * (xs ++ ys).length + 27)
      (fun v' => v' 0 = w.ptr ∧ v' 7 = c.ptr ∧ v' 8 = 0 ∧ v' (c.ptr - 1) = w.ptr ∧
        Stored v' w.ptr ((parent.length : ℤ) :: parent) ∧
        PacketData c (xs ++ ys) (v'.update 0 c.ptr)) := by
  have above := w.above
  obtain ⟨t, h, start, hk, ft, r7, r8, back, r143, r144, r145, r146, r147⟩ :=
    stageLayout_io (W := W) (b := w.ptr) (bn := bn) (n := n) (endAt := ep) (xAt := src)
      above hOld hSrc (by omega) r0 r110 r116 r114 r4 r6
  have same (i : ℕ) (keep : i < ep ∧ i ∉ ({7,8,117,143,144,145,146,147}:Finset ℕ)) : t i = u i :=
    ft _ (by simp [stageRegs] at *; omega)
  have basis : Stored t (w.ptr + 2) xs := stored_stable xRead ft (by intro i il; simp [stageRegs]; omega)
  obtain ⟨v, cp, fv, mat⟩ := copyFrom_path (W := W) (src := w.ptr + 2) (dst := ep + 2)
    (xs := xs) 143 145 144 (by decide) (by decide) (by decide)
    ((same 5 (by simp; omega)).trans r5) r143 r145 (hBn.symm ▸ r144)
    (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) basis xW
  have keepV (i : ℕ) (lo : i < ep + 2) (h : i ∉ Copy.bankWrites) : v i = t i :=
    fv _ (by simp [Copy.writes, Finset.mem_Ico, h]; omega)
  have propData : Stored v src ys := by
    have tY : Stored t src ys := stored_stable yRead ft (by intro i il; simp [stageRegs]; omega)
    exact stored_stable tY fv (by intro i il; simp [Copy.writes, Copy.bankWrites, Finset.mem_Ico]; omega)
  have xx : v 116 = src := (keepV 116 (by omega) (by decide)).trans ((same 116 (by simp; omega)).trans r116)
  have xz : v 5 = 0 := (keepV 5 (by omega) (by decide)).trans ((same 5 (by simp; omega)).trans r5)
  have v114 : v 114 = (2 * n : ℕ) := (keepV 114 (by omega) (by decide)).trans ((same 114 (by simp; omega)).trans r114)
  obtain ⟨z, cx, fz, vectors⟩ := copyFrom_path (W := W) (src := src) (dst := ep + 2 + bn)
    (xs := ys) 116 146 114 (by decide) (by decide) (by decide)
    xz xx ((keepV 146 (by omega) (by decide)).trans r146) (hYn.symm ▸ v114)
    (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)) propData yW
  have keepZ (i : ℕ) (lo : i < ep + 2 + bn) (h : i ∉ Copy.bankWrites) : z i = v i :=
    fz _ (by simp [Copy.writes, Finset.mem_Ico, h]; omega)
  have bank (i : ℕ) (h : i < ep) (d1 : i ∉ Copy.bankWrites)
      (d2 : i ∉ ({7,8,117,143,144,145,146,147}:Finset ℕ)) : z i = u i :=
    (keepZ i (by omega) d1).trans ((keepV i (by omega) d1).trans (same i ⟨h, d2⟩))
  have matZ : Stored z (ep + 2) xs := stored_stable mat fz (by intro i il; simp [Copy.writes, Copy.bankWrites, Finset.mem_Ico]; omega)
  have contents : Stored z (c.ptr + 1) (xs ++ ys) := by
    rw [cAt, show ep + 1 + 1 = ep + 2 by omega]; apply stored_append matZ; rw [hBn]; exact vectors
  have x7 : z 7 = c.ptr := by rw [cAt]; exact (keepZ 7 (by omega) (by decide)).trans ((keepV 7 (by omega) (by decide)).trans r7)
  have h147 : z 147 = ((xs ++ ys).length : ℤ) := by
    rw [List.length_append, hBn, hYn]; exact (keepZ 147 (by omega) (by decide)).trans ((keepV 147 (by omega) (by decide)).trans r147)
  obtain ⟨v', header, fv', data⟩ := setChildHeader (W := W) (w := w) (c := c) cHi gl
    (by rw [List.length_append, cAt, cHi]; omega)
    ((bank 4 (by omega) (by decide) (by decide)).trans r4)
    ((bank 1 (by omega) (by decide) (by decide)).trans r1)
    ((bank 2 (by omega) (by decide) (by decide)).trans r2)
    x7 h147 contents
  have rkeep (i : ℕ) (lo : i < ep + 1) (hb : i ≠ 257 ∧ i ≠ 148) : v' i = z i :=
    fv' _ (by simp [childHeadWrites, cAt, hb.1, hb.2]; omega)
  have parked : Stored v' w.ptr ((parent.length : ℤ) :: parent) := fun i il => by
    have last : w.ptr + i < ep := by simp at il; omega
    rw [rkeep _ (by omega) (by omega), bank _ last (by simp [Copy.bankWrites]; omega) (by simp; omega)]
    exact parentWords i il
  have back' : v' (c.ptr - 1) = w.ptr := by
    rw [cAt, show ep + 1 - 1 = ep by omega, rkeep _ (by omega) (by omega),
      keepZ _ (by omega) (by simp [Copy.bankWrites]; omega), keepV _ (by omega) (by simp [Copy.bankWrites]; omega)]
    exact back
  have pre : stageRegs ep ⊆ footprint w := fun i hh => by simp [stageRegs, footprint, Finset.mem_Ico] at hh ⊢; omega
  have fin : childHeadWrites c.ptr ⊆ footprint w := fun i hh => by simp [childHeadWrites, cAt, footprint, Finset.mem_Ico] at hh ⊢; omega
  refine ⟨v', h + ((8 * xs.length + 7) + ((8 * ys.length + 7) + 4)),
    start.seq (cp.seq (cx.seq header)), by rw [List.length_append, Nat.mul_add]; omega,
    (ft.mono pre).trans ((fv.mono (Copy.writes_subset (by omega) (by omega))).trans
      ((fz.mono (Copy.writes_subset (by omega) (by omega))).trans (fv'.mono fin))),
    (rkeep 0 (by omega) (by decide)).trans ((bank 0 (by omega) (by decide) (by decide)).trans r0),
    (rkeep 7 (by omega) (by decide)).trans x7,
    (rkeep 8 (by omega) (by decide)).trans ((keepZ 8 (by omega) (by decide)).trans ((keepV 8 (by omega) (by decide)).trans r8)),
    back', parked, data⟩

private theorem packetData_stored {w : Window} {xs : List ℤ} {m : Memory}
    (pk : PacketData w xs m) : Stored m w.ptr ((xs.length : ℤ) :: xs) := fun i il => by
  cases i with
  | zero => simpa using pk.head
  | succ i =>
    simpa [Nat.add_assoc, show 1 + i = i + 1 by omega] using pk.word i (by simpa using il)

theorem prepareCopySteps : PrepareCopySteps := by
  intro p a w b x m parent hi xWidth fit pk regs
  have fp := (coordinate_child_fits a x fit).1
  have clen := coordinatePayload_length a x
  have plen := updatePayload_length p a b x
  have blen := basisLength a.B
  have rEq : payloadEnd w (updatePayload p a b x) - 6 - 2 * a.n =
      w.ptr + 2 + (wordsB a.B).length + 2 * a.n := by unfold payloadEnd; omega
  have hbw : WordBound a (wordsB a.B) := fun _ hz =>
    seeded_bits a (List.mem_append_left _ (List.mem_append_left _ hz))
  have width := payload_width p a
  have xRead := update_readback pk
  have hRoom : payloadEnd w (updatePayload p a b x) + 2 + (wordsB a.B).length + 2 * a.n ≤ w.hi := by
    change (payloadEnd w (updatePayload p a b x) + 1) + (coordinatePayload a x).length + 1 +
      2 * page a.n a.S ≤ w.hi at fp; omega
  exact copyCoordinateCore (W := p.window a) (w := w) (c := coordinateChild w (updatePayload p a b x))
    (ep := payloadEnd w (updatePayload p a b x)) (bn := (wordsB a.B).length) (n := a.n)
    (src := w.ptr + 2 + (wordsB a.B).length + 2 * a.n)
    (parent := updatePayload p a b x) (xs := wordsB a.B) (ys := wordsV x)
    (globalHi p a hi) rfl rfl rfl rfl (vectorLength x) rfl
    (by unfold payloadEnd; omega) hRoom
    pk.base pk.brkReg pk.top regs.one regs.zero regs.two
    regs.endAt regs.vecLen (regs.vectorAt.trans (congrArg Int.ofNat rEq))
    (packetData_stored pk) xRead.basis xRead.proposal
    (fun z hz => (hbw z hz).trans (by omega)) (fun z hz => (xWidth z hz).trans (by omega))

end LinftySVP.Layered.Enumeration.Impl.Collect
