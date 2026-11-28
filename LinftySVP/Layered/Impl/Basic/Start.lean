import LinftySVP.Layered.Impl.Basic.Receive

/-! The first part of the basic loop: compute the child pointer from the
dimension and the input size exactly as the frozen child window does, write
the spill header and copy the initial incumbent into the spill page. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Algorithm Structured Model Kit Compose
open Leaf.Copy (Stored)
open Merge

/-- Constants of the Merge routines and the dimension. -/
def startHead : Ops := [.const 12 0,.const 13 1,.const 14 2,.const 15 3,.add 81 0 13,.load 40 81]

/-- Input size into register 80, `3^n` into register 42, then the child
pointer `mem[257]+page` into register 64. -/
def startCompute : Text :=
  .seq (block startHead) (.seq Merge.Machine.inputSizeCode (.seq (Merge.Machine.power 42 15 40)
    (.seq (block [.const 58 0]) Merge.Machine.addresses)))

/-- Spill address and the child pointer in its first cell. -/
def tailA : Ops := [.const 10 1,.load 11 0,.add 12 0 11,.add 12 12 10,.store 12 64]
/-- Dimension and the scale count cell. -/
def tailD : Ops := [.add 21 0 10,.load 22 21,.mul 23 22 22,.add 23 23 23,.add 24 21 23,.const 25 5,
  .add 24 24 25,.load 26 24]
/-- The rest of the spill header. -/
def tailB : Ops := [.add 27 24 10,.add 28 12 10,.store 28 26,.add 28 28 10,.store 28 27,.const 29 0,
  .add 28 28 10,.store 28 29,.add 28 28 10,.store 28 29]
/-- Loop guard and the copy cursor for the initial incumbent. -/
def tailC : Ops := [.add 4 26 29,.add 16 27 26,.add 16 16 26,.add 17 28 10,.add 18 22 22]

def scalesStart : Text :=
  .seq startCompute (.seq (block tailA) (.seq (block tailD) (.seq (block tailB)
    (.seq (block tailC) Leaf.Copy.code))))

local macro "trace_valid" : tactic => `(tactic|
  ((repeat' apply And.intro) <;>
    first | trivial | rfl | omega | ((repeat' split) <;> omega) | skip))

theorem pow_le_page (a : Input) : 3^a.n ≤ page a.n a.S := by
  unfold page pageFactor
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem size_le_page (a : Input) : a.S ≤ page a.n a.S := by
  have h : a.S ≤ (a.n+a.S+2)^2048 :=
    (show a.S ≤ a.n+a.S+2 by omega).trans (Nat.le_self_pow (by decide) _)
  exact (h.trans (by (unfold pageFactor; omega))).trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem size_le_width (a : Input) {w : Window} (fit : sized w a (treeDepth a.n+20) (seeded a)) :
    a.S ≤ (w.env 0).width := by
  have h : a.S ≤ stdWidth a := by
    unfold stdWidth
    have := Nat.le_self_pow (by decide : 6 ≠ 0) (a.n+a.S+payloadBits a+2)
    omega
  have h2 := fit.2
  simp only [Window.env]
  omega

private theorem start_head {w : Window} {m : Memory} {P n : ℕ} (above : 257 < P)
    (room : P+1 < w.hi) (nHi : n ≤ w.hi) (base : m 0 = P) (dim : m (P+1) = n) :
    let u := evalBlock startHead m
    Steps w (block startHead) m u 6 ∧ SameOutside ({12,13,14,15,40,81} : Finset ℕ) m u ∧
      u 12 = 0 ∧ u 13 = 1 ∧ u 14 = 2 ∧ u 15 = 3 ∧ u 40 = n := by
  let tr : List Words.Instruction :=
    [.lit 12 0,.lit 13 1,.lit 14 2,.lit 15 3,.add 81 0 13 P 1,.load 40 81 (P+1) n]
  have ok : Words.valid w ({12,13,14,15,40,81} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
       Words.Instruction.value,Finsupp.update_apply,base,dim] <;> trace_valid
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock startHead m = _ at e
  refine ⟨Steps.block startHead safe,evalBlock_frame fr,?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
     Finsupp.update_apply]

/-- The child pointer, from the caller's packet alone. Only registers 3 to
256 change. -/
theorem start_compute {a : Input} {w : Window} (fit : sized w a (treeDepth a.n+20) (seeded a))
    {m : Memory} (pd : PacketData w (seeded a) m) :
    ∃ v k, Steps w startCompute m v k ∧ k ≤ 34*a.S+5*a.n+99 ∧
      SameOutside (Finset.Ico 3 257) m v ∧ v 64 = (kid a w).ptr := by
  have above := w.above
  have hl := seeded_length' a
  have big : w.ptr+(seeded a).length+1+(treeDepth a.n+20)*page a.n a.S ≤ w.hi := fit.1
  have pageLe : page a.n a.S ≤ (treeDepth a.n+20)*page a.n a.S :=
    Nat.le_mul_of_pos_left _ (by omega)
  have sd := seededAt (m := m) (P := w.ptr) (stored_cons.mpr ⟨pd.head,fun i hi => pd.word i hi⟩)
  have pow3 := pow_le_page a
  have sizeLe := size_le_page a
  have sizeW := size_le_width a fit
  have wl := InputSize.length a
  obtain ⟨st1,fr1,c12,c13,c14,c15,c40⟩ := start_head (w := w) (m := m) (P := w.ptr) (n := a.n) above
    (by omega) (by have := Nat.le_mul_self a.n; omega) pd.base sd.dim
  set m1 := evalBlock startHead m
  have k1 : ∀ i, i ∉ ({12,13,14,15,40,81} : Finset ℕ) → m1 i = m i := fr1
  obtain ⟨m2,k₂,st2,c2,fr2,size⟩ := InputSize.steps (w := w) a m1
    ((k1 0 (by decide)).trans pd.base) c40 c12 c13 c14 c15
    (stored_keep sd.entries (fun i lo _ => k1 i (by simp; omega))) (by omega) (by omega) sizeW
  have w2 : ∀ i, i ∈ ({0,1,12,13,14,15,40,257} : Finset ℕ) → m2 i = m1 i := fun i hi =>
    fr2 i (by simp [InputSize.writes,InputSize.scanWrites,show ctl = 256 from rfl] at hi ⊢; omega)
  obtain ⟨m3,st3,fr3,pw⟩ := Powers.dynamic (w := w) (m := m2) 42 15 40 3 a.n (by decide) (by decide)
    ((w2 15 (by simp)).trans c15) ((w2 40 (by simp)).trans c40) ((w2 12 (by simp)).trans c12)
    ((w2 13 (by simp)).trans c13) (by omega) (by omega)
    (fun i hi => Rank.address_word w ((Nat.pow_le_pow_right (by decide) hi).trans (by omega)))
    (Rank.address_word w (by omega))
  have w3 : ∀ i, i ∈ ({0,1,12,13,14,15,40,80,257} : Finset ℕ) → m3 i = m2 i := fun i hi =>
    fr3 i (by simp [show ctl = 256 from rfl] at hi ⊢; omega)
  have st4 : Steps w (block [.const 58 0]) m3 (m3.update 58 0) 1 := by
    let tr : List Words.Instruction := [.lit 58 0]
    have ok : Words.valid w ({58} : Finset ℕ) tr m3 := by
      simp [tr,Words.valid,Words.Instruction.legal,Words.Instruction.dest]
    obtain ⟨safe,_,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
    have h := Steps.block (w := w) (m := m3) [.const (58 : Fin 256) 0] safe
    change evalBlock [.const (58 : Fin 256) 0] m3 = _ at e
    rw [e] at h
    simpa [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value]
      using h
  set m4 := m3.update 58 (0 : ℤ)
  have k4 : ∀ i, i ≠ 58 → m4 i = m3 i := fun i hi => by
    simp only [m4,Finsupp.update_apply,if_neg hi]
  have back4 : ∀ i, i ∈ ({0,1,12,13,14,15,40,257} : Finset ℕ) → m4 i = m1 i := fun i hi => by
    rw [k4 i (by simp at hi; omega),w3 i (by simp at hi ⊢; omega),w2 i hi]
  obtain ⟨m5,k₅,st5,c5,fr5,out⟩ := Addresses.steps (w := w) a m4 (w.ptr+(seeded a).length+1) 0
    ((k4 40 (by decide)).trans ((w3 40 (by simp)).trans ((w2 40 (by simp)).trans c40)))
    ((k4 80 (by decide)).trans ((w3 80 (by simp)).trans size))
    ((k4 42 (by decide)).trans pw) (by simp [m4])
    ((back4 12 (by simp)).trans c12) ((back4 13 (by simp)).trans c13)
    ((back4 14 (by simp)).trans c14) ((back4 1 (by simp)).trans ((k1 1 (by decide)).trans pd.brkReg))
    ((back4 257 (by simp)).trans ((k1 257 (by decide)).trans pd.brk)) (by omega) (by omega)
    (Nat.zero_le _)
  refine ⟨m5,_,st1.seq (st2.seq (st3.seq (st4.seq st5))),by omega,?_,?_⟩
  · refine (fr1.mono ?_).trans ((fr2.mono ?_).trans ((fr3.mono ?_).trans
      (((SameOutside.refl _ m3).update (show 58 ∈ Finset.Ico 3 257 by simp) 0).trans (fr5.mono ?_))))
    all_goals
      intro i hi
      simp [InputSize.writes,InputSize.scanWrites,Addresses.writes,show ctl = 256 from rfl] at hi ⊢
      omega
  · rw [out.child,(kid_geometry a w).ptr]

private theorem tail_a {w : Window} {m : Memory} {P l cp : ℕ} (above : 257 < P)
    (room : P+l+1 < w.hi) (cpHi : cp ≤ w.hi) (base : m 0 = P) (head : m P = l) (child : m 64 = cp) :
    let u := evalBlock tailA m
    Steps w (block tailA) m u 5 ∧ SameOutside ({10,11,12,P+l+1} : Finset ℕ) m u ∧
      u (P+l+1) = cp ∧ u 10 = 1 ∧ u 12 = (P+l+1 : ℕ) := by
  let tr : List Words.Instruction :=
    [.lit 10 1,.load 11 0 P l,.add 12 0 11 P l,.add 12 12 10 (P+l) 1,.store 12 64 (P+l+1) cp]
  have ok : Words.valid w ({10,11,12,P+l+1} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
       Words.Instruction.value,Finsupp.update_apply,base,head,child] <;> trace_valid
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock tailA m = _ at e
  refine ⟨Steps.block tailA safe,evalBlock_frame fr,?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
     Finsupp.update_apply] <;> trace_valid

private theorem tail_d {w : Window} {m : Memory} {P n q len : ℕ} (sq : n*n = q)
    (above : 257 < P) (room : P+1+(q+q)+5 < w.hi) (lenHi : len ≤ w.hi) (base : m 0 = P)
    (one : m 10 = 1) (dim : m (P+1) = n) (count : m (P+1+(q+q)+5) = len) :
    let u := evalBlock tailD m
    Steps w (block tailD) m u 8 ∧ SameOutside ({21,22,23,24,25,26} : Finset ℕ) m u ∧
      u 22 = n ∧ u 24 = (P+1+(q+q)+5 : ℕ) ∧ u 26 = len := by
  have nq : n ≤ q := by rw [← sq]; exact Nat.le_mul_self n
  let tr : List Words.Instruction :=
    [.add 21 0 10 P 1,.load 22 21 (P+1) n,.mul 23 22 22 n n,.add 23 23 23 q q,
     .add 24 21 23 (P+1) (q+q),.lit 25 5,.add 24 24 25 (P+1+(q+q)) 5,
     .load 26 24 (P+1+(q+q)+5) len]
  have ok : Words.valid w ({21,22,23,24,25,26} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
       Words.Instruction.value,Finsupp.update_apply,base,one,dim,count,sq] <;> trace_valid
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock tailD m = _ at e
  refine ⟨Steps.block tailD safe,evalBlock_frame fr,?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
     Finsupp.update_apply] <;> trace_valid

private theorem tail_b {w : Window} {m : Memory} {sv c6 len : ℕ} (high : 257 < sv)
    (room : sv+4 < w.hi) (c6Hi : c6+1 ≤ w.hi) (lenHi : len ≤ w.hi) (spill : m 12 = sv)
    (one : m 10 = 1) (cnt : m 24 = c6) (cntv : m 26 = len) :
    let u := evalBlock tailB m
    Steps w (block tailB) m u 10 ∧ SameOutside ({27,28,29,sv+1,sv+2,sv+3,sv+4} : Finset ℕ) m u ∧
      u (sv+1) = len ∧ u (sv+2) = (c6+1 : ℕ) ∧ u (sv+3) = 0 ∧ u (sv+4) = 0 ∧
      u 27 = (c6+1 : ℕ) ∧ u 28 = (sv+4 : ℕ) ∧ u 29 = 0 := by
  let tr : List Words.Instruction :=
    [.add 27 24 10 c6 1,.add 28 12 10 sv 1,.store 28 26 (sv+1) len,.add 28 28 10 (sv+1) 1,
     .store 28 27 (sv+2) (c6+1),.lit 29 0,.add 28 28 10 (sv+2) 1,.store 28 29 (sv+3) 0,
     .add 28 28 10 (sv+3) 1,.store 28 29 (sv+4) 0]
  have ok : Words.valid w ({27,28,29,sv+1,sv+2,sv+3,sv+4} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
       Words.Instruction.value,Finsupp.update_apply,spill,one,cnt,cntv] <;> trace_valid
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock tailB m = _ at e
  refine ⟨Steps.block tailB safe,evalBlock_frame fr,?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
     Finsupp.update_apply] <;> trace_valid

private theorem tail_c {w : Window} {m : Memory} {sv c7 len n : ℕ} (bank : 256 < w.hi)
    (room : c7+len+len ≤ w.hi)
    (svHi : sv+5 ≤ w.hi) (nHi : n+n ≤ w.hi) (h26 : m 26 = len) (h29 : m 29 = 0)
    (h27 : m 27 = (c7 : ℕ)) (h28 : m 28 = (sv+4 : ℕ)) (one : m 10 = 1) (dim : m 22 = n) :
    let u := evalBlock tailC m
    Steps w (block tailC) m u 5 ∧ SameOutside ({4,16,17,18} : Finset ℕ) m u ∧
      u 4 = len ∧ u 16 = (c7+len+len : ℕ) ∧ u 17 = (sv+5 : ℕ) ∧ u 18 = (n+n : ℕ) := by
  let tr : List Words.Instruction :=
    [.add 4 26 29 len 0,.add 16 27 26 c7 len,.add 16 16 26 (c7+len) len,.add 17 28 10 (sv+4) 1,
     .add 18 22 22 n n]
  have ok : Words.valid w ({4,16,17,18} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
       Words.Instruction.value,Finsupp.update_apply,h26,h29,h27,h28,one,dim] <;> trace_valid
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock tailC m = _ at e
  refine ⟨Steps.block tailC safe,evalBlock_frame fr,?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
     Finsupp.update_apply] <;> trace_valid

/-- Instructions of the start path. -/
def startCost (a : Input) : ℕ := 34*a.S+21*a.n+135

end LinftySVP.Layered.Main.Impl.Basic
