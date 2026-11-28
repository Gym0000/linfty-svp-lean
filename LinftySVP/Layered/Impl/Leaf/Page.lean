import LinftySVP.Layered.Impl.Leaf.RetryData
import LinftySVP.Layered.Impl.Merge.Addresses

/-! Materialize the leafLimit child window and exact list cap from the
dimension, the measured input length, and the computed height and intensity. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Page

open Algorithm Structured Model Kit
open LinftySVP.Layered.Main.Impl.Merge

private def initial : Ops :=
  [.const 12 0,.const 13 1,.const 14 2,.const 15 3,.add 40 27 12,.add 80 172 12,.const 58 0]
private def powers : Ops := [.add 207 64 12,.mul 214 8 14]
private def finish : Ops := [.mul 208 74 208]

def code : Text := .seq (block initial) (.seq (Machine.power 42 15 27)
  (.seq Machine.addresses (.seq (block powers) (.seq (Machine.power 208 14 214) (block finish)))))

def writes : Finset ℕ :=
  ({12,13,14,15,40,80,58,42,212,ctl,207,214,208} : Finset ℕ) ∪ Addresses.writes

def cost (n : ℕ) := 100+5*n+10*h n

private theorem prepare {a : Input} {w : Window} {m : Memory}
    (n : m 27 = a.n) (S : m 172 = a.S) (room : ctl < w.hi)
    (dn : a.n ≤ w.hi) (sz : a.S ≤ w.hi) :
    let u := evalBlock initial m
    Steps w (block initial) m u 7 ∧ SameOutside ({12,13,14,15,40,80,58} : Finset ℕ) m u ∧
      u 12 = 0 ∧ u 13 = 1 ∧ u 14 = 2 ∧ u 15 = 3 ∧ u 40 = a.n ∧ u 80 = a.S ∧ u 58 = 0 := by
  let tr : List Words.Instruction :=
    [.lit 12 0,.lit 13 1,.lit 14 2,.lit 15 3,.add 40 27 12 a.n 0,.add 80 172 12 a.S 0,.lit 58 0]
  have valid : Words.valid w {12,13,14,15,40,80,58} tr m := by
    change 256 < w.hi at room
    simp [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,n,S,sz,dn] <;> omega
  obtain ⟨safe,fr,eval⟩ := Words.trace room valid
  change safeBlock w initial m at safe
  change writesIn _ initial m at fr
  change evalBlock initial m = _ at eval
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  rw [eval]
  simp [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,
    Words.Instruction.value,Finsupp.update_apply]

private theorem latch {w : Window} {m : Memory} {b H : ℕ}
    (child : m 64 = b) (height : m 8 = H) (zero : m 12 = 0) (two : m 14 = 2)
    (room : ctl < w.hi) (cb : b ≤ w.hi) (hb : H ≤ w.hi) :
    let u := evalBlock powers m
    Steps w (block powers) m u 2 ∧ SameOutside ({207,214} : Finset ℕ) m u ∧ u 207 = b ∧ u 214 = (2*H : ℕ) := by
  let tr : List Words.Instruction := [.add 207 64 12 b 0,.mul 214 8 14 H 2]
  have valid : Words.valid w {207,214} tr m := by
    change 256 < w.hi at room
    simp [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Finsupp.update_apply,child,height,zero,two,cb,hb] <;> omega
  obtain ⟨safe,fr,eval⟩ := Words.trace room valid
  change safeBlock w powers m at safe
  change writesIn _ powers m at fr
  change evalBlock powers m = _ at eval
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  rw [eval]
  simp [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,
    Words.Instruction.value,Finsupp.update_apply,Nat.mul_comm]

private theorem cap_path {w : Window} {m : Memory} {N z : ℕ}
    (rate : m 74 = N) (power : m 208 = z) (room : ctl < w.hi) (nLim : N ≤ w.hi) (zLim : z ≤ w.hi) :
    let u := evalBlock finish m
    Steps w (block finish) m u 1 ∧ SameOutside ({208} : Finset ℕ) m u ∧ u 208 = (N*z : ℕ) := by
  let tr : List Words.Instruction := [.mul 208 74 208 N z]
  have valid : Words.valid w {208} tr m := by
    simp [tr,Words.valid,Words.Instruction.legal,Words.Instruction.dest,rate,power,nLim,zLim]
  obtain ⟨safe,fr,eval⟩ := Words.trace room valid
  change safeBlock w finish m at safe
  change writesIn _ finish m at fr
  change evalBlock finish m = _ at eval
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  rw [eval]
  simp [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,
    Words.Instruction.value,Finsupp.update_apply]

theorem path {a : Input} {w : Window} {m : Memory} {b : ℕ}
    (dim : m 27 = a.n) (S : m 172 = a.S) (height : m 8 = h a.n) (intensity : m 74 = N a.n)
    (base : m 1 = 257) (free : m 257 = b) (low : 257 < b) (room : b+page a.n a.S ≤ w.hi) :
    ∃ u k, Steps w code m u k ∧ k ≤ cost a.n ∧ SameOutside writes m u ∧
      u 207 = (b+page a.n a.S : ℕ) ∧ u 208 = Lcap a.n := by
  have safe : ctl < w.hi := by change 256 < w.hi; omega
  let n := a.n
  let H := h n
  let P := page a.n a.S
  have big : (n+a.S+2)^2048 ≤ P :=
    (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have dimSize : n+a.S+2 ≤ P := (Nat.le_self_pow (by decide : 2048 ≠ 0) _).trans big
  have cp : 3^n ≤ P := Nat.le_mul_of_pos_right _ (by unfold pageFactor; positivity)
  have limit : Lcap n ≤ P := by
    have cap : (4*n+16)*Lcap n + packetPadding n a.S ≤ P := packet_capacity a.n a.S
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 4*n+16)).trans (by change _ ≤ P; omega)
  have Ldef : Lcap n = N n*2^(2*H) := rfl
  have vSize : 2^(2*H) ≤ w.hi :=
    (Nat.le_mul_of_pos_left _ (N_pos n)).trans (Ldef ▸ limit.trans (by change P ≤ _; omega))
  have once : 2*H ≤ w.hi := (Nat.le_of_lt Nat.lt_two_pow_self).trans vSize
  have Nw : N n ≤ w.hi := by
    have b : N n ≤ Lcap n := Nat.le_mul_of_pos_right _ (by change 0 < 2^(2*H); positivity)
    exact b.trans (limit.trans (by change P ≤ _; omega))
  obtain ⟨first,ff,z,o,two,three,dimension,size,zero⟩ := prepare dim S safe
    (by change n ≤ _; omega) (by omega)
  let v := evalBlock initial m
  obtain ⟨t,measure,wf,C⟩ := Powers.dynamic 42 15 27 3 n (by decide) (by decide) three
    ((ff 27 (by decide)).trans dim) z o safe (by omega)
    (fun j hj => address_word (w := w) ((Nat.pow_le_pow_right (by decide : 0 < 3) hj).trans (cp.trans (by omega))))
    (address_word (addr := 3) (by omega))
  let used := ({12,13,14,15,40,80,58,42,212,ctl} : Finset ℕ)
  have before : SameOutside used m t := (ff.mono (by decide)).trans (wf.mono (by decide))
  have copy (r : ℕ) (hr : r ∉ ({42,212,ctl} : Finset ℕ)) := wf r hr
  obtain ⟨y,j,pg,jb,gf,addr⟩ := Addresses.steps a t b 0
    ((copy 40 (by decide)).trans dimension)
    ((copy 80 (by decide)).trans size) C ((copy 58 (by decide)).trans zero)
    ((copy 12 (by decide)).trans z) ((copy 13 (by decide)).trans o) ((copy 14 (by decide)).trans two)
    ((before 1 (by decide)).trans base) ((before 257 (by decide)).trans free) low room (Nat.zero_le _)
  have all : SameOutside (used ∪ Addresses.writes) m y := before.union_trans gf
  obtain ⟨mark,keep,child,exponent⟩ := latch addr.child ((all 8 (by decide)).trans height)
    ((gf 12 (by decide)).trans ((copy 12 (by decide)).trans z))
    ((gf 14 (by decide)).trans ((copy 14 (by decide)).trans two)) safe (by omega) (by change H ≤ w.hi; omega)
  obtain ⟨s,cap,cf,math⟩ := Powers.dynamic 208 14 214 2 (2*H) (by decide) (by decide)
    ((keep 14 (by decide)).trans ((gf 14 (by decide)).trans ((copy 14 (by decide)).trans two)))
    exponent ((keep 12 (by decide)).trans ((gf 12 (by decide)).trans ((copy 12 (by decide)).trans z)))
    ((keep 13 (by decide)).trans ((gf 13 (by decide)).trans ((copy 13 (by decide)).trans o))) safe once
    (fun j hj => address_word (w := w) ((Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans vSize))
    (address_word (addr := 2) (by omega))
  obtain ⟨last,lf,done⟩ := cap_path
    ((cf 74 (by decide)).trans ((keep 74 (by decide)).trans ((all 74 (by decide)).trans intensity)))
    math safe Nw vSize
  have frame : SameOutside writes m (evalBlock finish s) :=
    ((((all.mono (by decide)).trans (keep.mono (by decide))).trans (cf.mono (by decide))).trans (lf.mono (by decide)))
  exact ⟨_,7+((5*n+5)+(j+(2+((5*(2*H)+5)+1)))),first.seq (measure.seq (pg.seq (mark.seq (cap.seq last)))),
    by unfold cost; dsimp [H,n]; omega,frame,
    (lf 207 (by decide)).trans ((cf 207 (by decide)).trans child),done⟩

end LinftySVP.Layered.Main.Impl.Leaf.Page
