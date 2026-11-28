import LinftySVP.Layered.Impl.Basic.Seeded

/-! Marshalling before a call: the child packet is the concatenation of at
most four stored blocks. One head computes every candidate source address
from register zero and the spill header; each site then emits its blocks and
writes the packet header, the break and the back link. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Basic
open Algorithm Structured Model Kit Compose
open Leaf.Copy (Stored)
open Merge

/-- Addresses of all blocks a basic site can stage, in four blocks. -/
def headA : Ops := [.const 10 1,.load 11 0,.add 12 0 11,.add 12 12 10,.load 7 12,.const 8 0,.add 13 7 10]
def headB : Ops := [.add 21 0 10,.load 22 21,.mul 23 22 22,.add 23 23 23,.add 24 23 10]
def headC : Ops := [.const 14 2,.add 25 12 14,.load 25 25,.const 15 3,.add 26 12 15,.load 26 26]
def headD : Ops :=
  [.const 15 5,.add 33 12 15,.add 32 22 22,.add 27 33 32,.const 15 4,.add 28 12 15,.add 29 21 24,
   .const 15 6,.add 30 23 22,.add 30 30 15,.add 31 27 30]

def prepHead : Text := .seq (block headA) (.seq (block headB) (.seq (block headC) (block headD)))

def prepRegs : Finset ℕ := {7,8,10,11,12,13,14,15,21,22,23,24,25,26,27,28,29,30,31,32,33}

/-- Length, break and back link of the staged packet. -/
def prepTail : Ops := [.sub 34 13 7,.sub 34 34 10,.store 7 34,.store 1 13,.sub 35 7 10,.store 35 0]

local macro "trace_valid" : tactic => `(tactic|
  ((repeat' apply And.intro) <;>
    first | trivial | rfl | omega | ((repeat' split) <;> omega) | skip))

private theorem block_a {w : Window} {m : Memory} {P l cp : ℕ} (above : 257 < P)
    (lo : P+l+1 < cp) (room : cp+1 ≤ w.hi) (base : m 0 = P) (head : m P = l)
    (child : m (P+l+1) = cp) :
    let u := evalBlock headA m
    Steps w (block headA) m u 7 ∧ SameOutside ({7,8,10,11,12,13} : Finset ℕ) m u ∧
      u 7 = cp ∧ u 8 = 0 ∧ u 10 = 1 ∧ u 12 = (P+l+1 : ℕ) ∧ u 13 = (cp+1 : ℕ) := by
  let tr : List Words.Instruction :=
    [.lit 10 1,.load 11 0 P l,.add 12 0 11 P l,.add 12 12 10 (P+l) 1,.load 7 12 (P+l+1) cp,
     .lit 8 0,.add 13 7 10 cp 1]
  have ok : Words.valid w ({7,8,10,11,12,13} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
       Words.Instruction.value,Finsupp.update_apply,base,head,child] <;> trace_valid
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock headA m = _ at e
  refine ⟨Steps.block headA safe,evalBlock_frame fr,?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
     Finsupp.update_apply]

private theorem block_b {w : Window} {m : Memory} {P n q : ℕ} (sq : n*n = q) (above : 257 < P)
    (room : P+2+2*q ≤ w.hi) (base : m 0 = P) (one : m 10 = 1) (dim : m (P+1) = n) :
    let u := evalBlock headB m
    Steps w (block headB) m u 5 ∧ SameOutside ({21,22,23,24} : Finset ℕ) m u ∧
      u 21 = (P+1 : ℕ) ∧ u 22 = n ∧ u 23 = (q+q : ℕ) ∧ u 24 = (q+q+1 : ℕ) := by
  have nq : n ≤ q := by rw [← sq]; exact Nat.le_mul_self n
  let tr : List Words.Instruction :=
    [.add 21 0 10 P 1,.load 22 21 (P+1) n,.mul 23 22 22 n n,.add 23 23 23 q q,
     .add 24 23 10 (q+q) 1]
  have ok : Words.valid w ({21,22,23,24} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
       Words.Instruction.value,Finsupp.update_apply,base,one,dim,sq] <;> trace_valid
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock headB m = _ at e
  refine ⟨Steps.block headB safe,evalBlock_frame fr,?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
     Finsupp.update_apply,sq]

private theorem block_c {w : Window} {m : Memory} {sv sp ll : ℕ} (above : 257 < sv)
    (room : sv+4 ≤ w.hi) (spHi : sp ≤ w.hi) (llHi : ll ≤ w.hi) (spill : m 12 = sv)
    (s2 : m (sv+2) = sp) (s3 : m (sv+3) = ll) :
    let u := evalBlock headC m
    Steps w (block headC) m u 6 ∧ SameOutside ({14,15,25,26} : Finset ℕ) m u ∧
      u 14 = 2 ∧ u 25 = sp ∧ u 26 = ll := by
  let tr : List Words.Instruction :=
    [.lit 14 2,.add 25 12 14 sv 2,.load 25 25 (sv+2) sp,.lit 15 3,.add 26 12 15 sv 3,
     .load 26 26 (sv+3) ll]
  have ok : Words.valid w ({14,15,25,26} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
       Words.Instruction.value,Finsupp.update_apply,spill,s2,s3] <;> trace_valid
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock headC m = _ at e
  refine ⟨Steps.block headC safe,evalBlock_frame fr,?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
     Finsupp.update_apply]

private theorem block_d {w : Window} {m : Memory} {P sv n q : ℕ} (above : 257 < P)
    (room : sv+5+(n+n)+(q+q+n+6) ≤ w.hi) (low : P+1+(q+q+1) ≤ w.hi) (spill : m 12 = sv)
    (dim : m 22 = n) (bas : m 21 = (P+1 : ℕ)) (cnt : m 24 = (q+q+1 : ℕ)) (sq : m 23 = (q+q : ℕ)) :
    let u := evalBlock headD m
    Steps w (block headD) m u 11 ∧ SameOutside ({15,27,28,29,30,31,32,33} : Finset ℕ) m u ∧
      u 27 = (sv+5+(n+n) : ℕ) ∧ u 28 = (sv+4 : ℕ) ∧ u 29 = (P+1+(q+q+1) : ℕ) ∧
      u 30 = (q+q+n+6 : ℕ) ∧ u 31 = (sv+5+(n+n)+(q+q+n+6) : ℕ) ∧ u 32 = (n+n : ℕ) ∧
      u 33 = (sv+5 : ℕ) := by
  let tr : List Words.Instruction :=
    [.lit 15 5,.add 33 12 15 sv 5,.add 32 22 22 n n,.add 27 33 32 (sv+5) (n+n),.lit 15 4,
     .add 28 12 15 sv 4,.add 29 21 24 (P+1) (q+q+1),.lit 15 6,.add 30 23 22 (q+q) n,
     .add 30 30 15 (q+q+n) 6,.add 31 27 30 (sv+5+(n+n)) (q+q+n+6)]
  have ok : Words.valid w ({15,27,28,29,30,31,32,33} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
       Words.Instruction.value,Finsupp.update_apply,spill,dim,bas,cnt,sq] <;> trace_valid
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock headD m = _ at e
  refine ⟨Steps.block headD safe,evalBlock_frame fr,?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
     Finsupp.update_apply]

/-- Registers after the head, for packet `P`, spill page `sv`, `q = n*n`,
scale pointer `sp`, log length `ll` and child packet `cp`. -/
structure HeadOut (u : Memory) (P sv n q sp ll cp : ℕ) : Prop where
  r7 : u 7 = cp
  r8 : u 8 = 0
  r10 : u 10 = 1
  r13 : u 13 = (cp+1 : ℕ)
  r14 : u 14 = 2
  r21 : u 21 = (P+1 : ℕ)
  r24 : u 24 = (2*q+1 : ℕ)
  r25 : u 25 = sp
  r26 : u 26 = ll
  r27 : u 27 = (sv+5+2*n : ℕ)
  r28 : u 28 = (sv+4 : ℕ)
  r29 : u 29 = (P+2*q+2 : ℕ)
  r30 : u 30 = (6+n+2*q : ℕ)
  r31 : u 31 = (sv+5+2*n+(6+n+2*q) : ℕ)
  r32 : u 32 = (2*n : ℕ)
  r33 : u 33 = (sv+5 : ℕ)

/-- The head on plain numbers: packet at `P` of payload length `l`, spill
page at `P+l+1`, child packet at `cp`, `q = n*n`. -/
theorem head_path {w : Window} {m : Memory} {P l n q sp ll cp : ℕ} (sq : n*n = q)
    (above : 257 < P) (lo : P+l+1+5+2*n+(6+n+2*q) < cp) (room : cp+1 ≤ w.hi) (basis : 2+2*q ≤ l)
    (spHi : sp ≤ w.hi) (llHi : ll ≤ w.hi)
    (base : m 0 = P) (head : m P = l) (dim : m (P+1) = n) (child : m (P+l+1) = cp)
    (s2 : m (P+l+1+2) = sp) (s3 : m (P+l+1+3) = ll) :
    ∃ u, Steps w prepHead m u 29 ∧ SameOutside prepRegs m u ∧ HeadOut u P (P+l+1) n q sp ll cp := by
  obtain ⟨sa,fa,a7,a8,a10,a12,a13⟩ := block_a (w := w) (m := m) above (by omega) room base head child
  set ma := evalBlock headA m
  have ka : ∀ i, i ∉ ({7,8,10,11,12,13} : Finset ℕ) → ma i = m i := fa
  obtain ⟨sb,fb,b21,b22,b23,b24⟩ := block_b (w := w) (m := ma) sq above (by omega)
    ((ka 0 (by decide)).trans base) a10 ((ka _ (by simp; omega)).trans dim)
  set mb := evalBlock headB ma
  have kb : ∀ i, i ∉ ({21,22,23,24} : Finset ℕ) → mb i = ma i := fb
  obtain ⟨sc,fc,c14,c25,c26⟩ := block_c (w := w) (m := mb) (sv := P+l+1) (by omega) (by omega)
    spHi llHi ((kb 12 (by decide)).trans a12) ((kb _ (by simp; omega)).trans
      ((ka _ (by simp; omega)).trans s2)) ((kb _ (by simp; omega)).trans ((ka _ (by simp; omega)).trans s3))
  set mc := evalBlock headC mb
  have kc : ∀ i, i ∉ ({14,15,25,26} : Finset ℕ) → mc i = mb i := fc
  obtain ⟨sd,fd,d27,d28,d29,d30,d31,d32,d33⟩ := block_d (w := w) (m := mc) (P := P) (sv := P+l+1)
    (n := n) (q := q) above (by omega) (by omega) ((kc 12 (by decide)).trans ((kb 12 (by decide)).trans a12))
    ((kc 22 (by decide)).trans b22) ((kc 21 (by decide)).trans b21) ((kc 24 (by decide)).trans b24)
    ((kc 23 (by decide)).trans b23)
  set md := evalBlock headD mc
  have kd : ∀ i, i ∉ ({15,27,28,29,30,31,32,33} : Finset ℕ) → md i = mc i := fd
  refine ⟨md,sa.seq (sb.seq (sc.seq sd)),?_,?_⟩
  · refine (fa.mono ?_).trans ((fb.mono ?_).trans ((fc.mono ?_).trans (fd.mono ?_))) <;> decide
  have back : ∀ i r, i ∉ ({15,27,28,29,30,31,32,33} : Finset ℕ) → i ∉ ({14,15,25,26} : Finset ℕ) →
      i ∉ ({21,22,23,24} : Finset ℕ) → ma i = r → md i = r := fun i r h1 h2 h3 h =>
    (kd i h1).trans ((kc i h2).trans ((kb i h3).trans h))
  exact ⟨back 7 _ (by decide) (by decide) (by decide) a7,back 8 _ (by decide) (by decide) (by decide) a8,
    back 10 _ (by decide) (by decide) (by decide) a10,back 13 _ (by decide) (by decide) (by decide) a13,
    (kd 14 (by decide)).trans c14,(kd 21 (by decide)).trans ((kc 21 (by decide)).trans b21),
    (kd 24 (by decide)).trans ((kc 24 (by decide)).trans (b24.trans (by push_cast; ring))),
    (kd 25 (by decide)).trans c25,(kd 26 (by decide)).trans c26,d27.trans (by push_cast; ring),d28,
    d29.trans (by push_cast; ring),d30.trans (by push_cast; ring),d31.trans (by push_cast; ring),
    d32.trans (by push_cast; ring),d33⟩

theorem tail_block {w : Window} {m : Memory} {P cp t : ℕ} (above : 257 < P) (lo : P < cp)
    (room : cp+1+t ≤ w.hi) (base : m 0 = P) (brk : m 1 = 257) (child : m 7 = cp)
    (one : m 10 = 1) (cur : m 13 = (cp+1+t : ℕ)) :
    let u := evalBlock prepTail m
    Steps w (block prepTail) m u 6 ∧ SameOutside ({34,35,cp,257,cp-1} : Finset ℕ) m u ∧
      u cp = t ∧ u 257 = (cp+1+t : ℕ) ∧ u (cp-1) = P := by
  let tr : List Words.Instruction :=
    [.sub 34 13 7 (cp+1+t) cp,.sub 34 34 10 (1+t) 1,.store 7 34 cp t,.store 1 13 257 (cp+1+t),
     .sub 35 7 10 cp 1,.store 35 0 (cp-1) P]
  have ok : Words.valid w ({34,35,cp,257,cp-1} : Finset ℕ) tr m := by
    simp (config := {failIfUnchanged := false}) (disch := omega)
      [tr,Words.valid,Words.Instruction.legal,Words.Instruction.put,Words.Instruction.dest,
       Words.Instruction.value,Finsupp.update_apply,base,brk,child,one,cur] <;>
    (repeat' apply And.intro) <;>
    first | trivial | rfl | omega | ((repeat' split) <;> omega) | skip
  obtain ⟨safe,fr,e⟩ := Words.trace (show ctl < w.hi by change 256 < w.hi; omega) ok
  change evalBlock prepTail m = _ at e
  refine ⟨Steps.block prepTail safe,evalBlock_frame fr,?_⟩
  rw [e]
  simp (config := {failIfUnchanged := false}) (disch := omega)
    [tr,Words.replay,Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,
     Finsupp.update_apply]
  omega

/-! ### Blocks a site can stage -/

inductive Src | basis | scale | log | zero | depth | grid | offset | best

def Src.regs : Src → Fin 256 × Fin 256
  | .basis => (21,24) | .scale => (25,14) | .log => (27,26) | .zero => (28,10)
  | .depth => (29,10) | .grid => (27,30) | .offset => (31,32) | .best => (33,32)

theorem Src.free (x : Src) : Free x.regs.1 ∧ Free x.regs.2 := by
  cases x <;> simp [Src.regs,Free]

/-- The words of a block in a home memory. -/
def Src.words (a : Input) (rem : ℕ) (bw log : List ℤ) : Src → List ℤ
  | .basis => wordsB a.B
  | .scale => wordsQ (scaleOf a rem)
  | .log => log
  | .zero => [0]
  | .depth => [(treeDepth a.n : ℤ)]
  | .grid => log.take (gridLen a.n)
  | .offset => (log.drop (gridLen a.n)).take (2*a.n)
  | .best => bw

/-- The first cell of a block, for the packet at `P` and the spill page at `sv`. -/
def Src.addr (P sv n sp : ℕ) : Src → ℕ
  | .basis => P+1
  | .scale => sp
  | .log | .grid => sv+5+2*n
  | .zero => sv+4
  | .depth => P+2*(n*n)+2
  | .offset => sv+5+2*n+gridLen n
  | .best => sv+5

/-- The two blocks cut from the log need a log of tree shape. -/
def Src.fine (a : Input) (log : List ℤ) : Src → Prop
  | .grid => gridLen a.n ≤ log.length
  | .offset => gridLen a.n+2*a.n ≤ log.length
  | _ => True

def Src.seg (a : Input) (rem : ℕ) (bw log : List ℤ) (P sv sp : ℕ) (x : Src) : Seg :=
  ⟨x.regs.1,x.regs.2,x.addr P sv a.n sp,x.words a rem bw log⟩

def prepCode (xs : List Src) : Text := .seq prepHead (.seq (emit (xs.map Src.regs)) (block prepTail))

theorem src_stored {a : Input} {w c : Window} {rem : ℕ} {bw log : List ℤ} {m : Memory}
    (pos : 0 < rem) (le : rem ≤ (grid a).length) (bwLen : bw.length = 2*a.n)
    (home : Home a w c rem bw log m) (x : Src) :
    Stored m (x.addr w.ptr (w.ptr+(seeded a).length+1) a.n (scalePtr a w rem))
      (x.words a rem bw log) := by
  have sd := seededAt home.parent
  obtain ⟨_,_,_,_,s4,sb,sl⟩ := saved_iff.mp home.saved
  rw [bwLen] at sl
  cases x
  · exact sd.basis
  · exact sd.scale pos le
  · exact sl
  · exact stored_cons.mpr ⟨s4,stored_nil _ _⟩
  · exact stored_cons.mpr ⟨sd.depth,stored_nil _ _⟩
  · exact stored_take sl _
  · exact stored_take (stored_drop sl _) _
  · exact sb

theorem src_ready {a : Input} {w : Window} {rem : ℕ} {bw log : List ℤ} {m u : Memory}
    {P sv q sp cp : ℕ} (sq : a.n*a.n = q) (x : Src) (fx : x.fine a log)
    (out : HeadOut u P sv a.n q sp log.length cp) (bwLen : bw.length = 2*a.n)
    (above : 257 < P) (psv : P < sv) (psp : P ≤ sp) (b1 : P+2+2*q ≤ cp) (b2 : sp+2 ≤ cp)
    (b3 : sv+5+2*a.n+log.length ≤ cp)
    (stored : Stored m (x.addr P sv a.n sp) (x.words a rem bw log))
    (keep : ∀ i, 257 < i → u i = m i)
    (width : ∀ z ∈ x.words a rem bw log, bits z ≤ (w.env 0).width) :
    (Src.seg a rem bw log P sv sp x).Ready w u (cp+1) := by
  have wl : (wordsB a.B).length = 1+2*q := by rw [wordsB_length,Nat.mul_assoc,sq]
  have lo : 257 < x.addr P sv a.n sp := by cases x <;> simp only [Src.addr] <;> omega
  refine ⟨x.free.1,x.free.2,lo,?_,?_,?_,stored_keep stored (fun i l _ => keep i (by
    change x.addr P sv a.n sp ≤ i at l; omega)),width⟩
  · cases x <;> simp only [Src.seg,Src.addr,Src.words,Src.fine,gridLen,wl,sq,List.length_take,
      List.length_drop,List.length_cons,List.length_nil,wordsQ,bwLen] at fx ⊢ <;> omega
  · cases x
    · exact out.r21
    · exact out.r25
    · exact out.r27
    · exact out.r28
    · exact out.r29.trans (by rw [← sq]; rfl)
    · exact out.r27
    · exact out.r31.trans (by
        change _ = ((sv+5+2*a.n+gridLen a.n : ℕ) : ℤ)
        rw [gridLen,Nat.mul_assoc,sq])
    · exact out.r33
  · cases x
    · change u 24 = (((wordsB a.B).length : ℕ) : ℤ)
      rw [out.r24,wl]; push_cast; ring
    · change u 14 = (((wordsQ (scaleOf a rem)).length : ℕ) : ℤ)
      rw [out.r14]; rfl
    · exact out.r26
    · change u 10 = (([(0 : ℤ)].length : ℕ) : ℤ)
      rw [out.r10]; rfl
    · change u 10 = (([(treeDepth a.n : ℤ)].length : ℕ) : ℤ)
      rw [out.r10]; rfl
    · change u 30 = (((log.take (gridLen a.n)).length : ℕ) : ℤ)
      simp only [Src.fine] at fx
      rw [out.r30,List.length_take,min_eq_left fx,gridLen,Nat.mul_assoc,sq]
    · change u 32 = ((((log.drop (gridLen a.n)).take (2*a.n)).length : ℕ) : ℤ)
      simp only [Src.fine] at fx
      rw [out.r32,List.length_take,List.length_drop,min_eq_left (by omega)]
    · change u 32 = ((bw.length : ℕ) : ℤ)
      rw [out.r32,bwLen]

/-- Marshal the blocks `xs` from a home memory into the child packet. -/
theorem prep_path {a : Input} {w : Window} (fit : sized w a (treeDepth a.n+20) (seeded a))
    (xs : List Src) {rem : ℕ} {bw log : List ℤ} {m : Memory} (pos : 0 < rem)
    (le : rem ≤ (grid a).length) (bwLen : bw.length = 2*a.n) (fine : ∀ x ∈ xs, x.fine a log)
    (cap : log.length ≤ logCap a)
    (words : ∀ z ∈ xs.flatMap (Src.words a rem bw log), bits z ≤ (w.env 0).width)
    (room : (kid a w).ptr+(xs.flatMap (Src.words a rem bw log)).length+1 ≤ w.hi)
    (home : Home a w (kid a w) rem bw log m) :
    ∃ u, Steps w (prepCode xs) m u (35+8*(xs.flatMap (Src.words a rem bw log)).length+8*xs.length) ∧
      SameOutside (footprint w) m u ∧
      Staged w (kid a w) (seeded a) (savedWords a w (kid a w) rem bw log)
        (xs.flatMap (Src.words a rem bw log)) u := by
  have above := w.above
  have geo := kid_geometry a w
  have hl := seeded_length' a
  have pr := page_room a
  have big : w.ptr+(seeded a).length+1+(treeDepth a.n+20)*page a.n a.S ≤ w.hi := fit.1
  have pageLe : page a.n a.S ≤ (treeDepth a.n+20)*page a.n a.S :=
    Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨q,sq⟩ : ∃ q, a.n*a.n = q := ⟨_,rfl⟩
  have lc : logCap a = 8+3*a.n+2*q+4*(a.n*Lcap a.n) := by unfold logCap; rw [sq]
  rw [sq] at hl
  have cpv : (kid a w).ptr = w.ptr+(seeded a).length+1+page a.n a.S := geo.ptr
  have spv : scalePtr a w rem = w.ptr+2*q+7+2*((grid a).length-rem) := by
    unfold scalePtr; rw [Nat.mul_assoc,sq]
  obtain ⟨s0,_,s2,s3,_,_,_⟩ := saved_iff.mp home.saved
  have sd := seededAt home.parent
  set ys := xs.flatMap (Src.words a rem bw log) with hys
  obtain ⟨u1,st1,fr1,out⟩ := head_path (w := w) (m := m) (P := w.ptr) (l := (seeded a).length)
    (n := a.n) (q := q) (sp := scalePtr a w rem) (ll := log.length) (cp := (kid a w).ptr) sq above
    (by omega) (by omega) (by omega) (by omega) (by omega) home.base sd.head sd.dim s0 s2 s3
  have keep1 : ∀ i, 257 < i → u1 i = m i := fun i hi => fr1 i (by simp [prepRegs]; omega)
  have reg1 : ∀ r, r ≤ 6 → u1 r = m r := fun r hr => fr1 r (by simp [prepRegs]; omega)
  let segs := xs.map (Src.seg a rem bw log w.ptr (w.ptr+(seeded a).length+1) (scalePtr a w rem))
  have flat : segs.flatMap Seg.words = ys := by
    simp only [segs,hys,List.flatMap_map]; rfl
  have regsEq : segs.map Seg.regs = xs.map Src.regs := by
    simp only [segs,List.map_map]; rfl
  have ready : ∀ y ∈ segs, y.Ready w u1 ((kid a w).ptr+1) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact src_ready sq x (fine x hx) out bwLen above (by omega) (by omega) (by omega) (by omega)
      (by omega) (src_stored pos le bwLen home x) keep1
      (fun z hz => words z (List.mem_flatMap.mpr ⟨x,hx,hz⟩))
  obtain ⟨u2,st2,fr2,stored2,cur2⟩ := emit_path segs u1 ((kid a w).ptr+1) ready out.r8 out.r13
    (by omega) (by rw [flat]; omega)
  rw [flat] at st2 fr2 stored2 cur2
  rw [regsEq,List.length_map] at st2
  have reg2 : ∀ r, r ≤ 12 → u2 r = u1 r := fun r hr =>
    fr2 r (emitWrites_low (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega))
  have cell2 : ∀ i, 257 < i → i < (kid a w).ptr+1 → u2 i = u1 i := fun i lo hi =>
    fr2 i (emitWrites_cell lo (Or.inl hi))
  obtain ⟨st3,fr3,t0,t1,t2⟩ := tail_block (w := w) (m := u2) (P := w.ptr) (cp := (kid a w).ptr)
    (t := ys.length) above (by omega) (by omega) ((reg2 0 (by omega)).trans ((reg1 0 (by omega)).trans
      home.base)) ((reg2 1 (by omega)).trans ((reg1 1 (by omega)).trans home.brk))
    ((reg2 7 (by omega)).trans out.r7) ((reg2 10 (by omega)).trans out.r10) cur2
  set u3 := evalBlock prepTail u2
  have keep3 : ∀ i, i ∉ ({34,35,(kid a w).ptr,257,(kid a w).ptr-1} : Finset ℕ) → u3 i = u2 i := fr3
  have back : ∀ i, w.ptr ≤ i → i < (kid a w).ptr-1 → u3 i = m i := fun i lo hi =>
    (keep3 i (by simp; omega)).trans ((cell2 i (by omega) (by omega)).trans (keep1 i (by omega)))
  have regs : ∀ r, r ≤ 6 → u3 r = m r := fun r hr =>
    (keep3 r (by simp; omega)).trans ((reg2 r (by omega)).trans (reg1 r hr))
  refine ⟨u3,?_,?_,⟨(regs 0 (by omega)).trans home.base,?_,?_,?_,?_,?_,t2⟩⟩
  · have h := st1.seq (st2.seq st3)
    rwa [show 29+(8*ys.length+8*xs.length+6) = 35+8*ys.length+8*xs.length by omega] at h
  · refine (fr1.mono ?_).trans ((fr2.mono ?_).trans (fr3.mono ?_)) <;> intro i hi <;>
    simp only [prepRegs,emitWrites,Leaf.Copy.writes,Leaf.Copy.bankWrites,Finset.mem_insert,
      Finset.mem_union,Finset.mem_singleton,Finset.mem_Ico] at hi <;>
    simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico] <;> omega
  · exact (keep3 7 (by simp; omega)).trans ((reg2 7 (by omega)).trans out.r7)
  · exact (keep3 8 (by simp; omega)).trans ((reg2 8 (by omega)).trans out.r8)
  · have upd : ∀ i, i ≠ 0 → (u3.update 0 ((kid a w).ptr : ℤ)) i = u3 i := fun i hi => by
      rw [Finsupp.update_apply,if_neg hi]
    refine ⟨by rw [Finsupp.update_apply,if_pos rfl],?_,?_,?_,by rw [geo.top]; omega,?_,?_⟩
    · rw [upd 1 (by omega)]; exact (regs 1 (by omega)).trans home.brk
    · rw [upd 2 (by omega),geo.top]; exact (regs 2 (by omega)).trans home.top
    · rw [upd 257 (by omega),t1]; push_cast; ring
    · rw [upd _ (by omega),t0]
    · intro i hi
      rw [upd _ (by omega),keep3 _ (by simp; omega)]
      exact stored2 i hi
  · exact stored_keep home.parent (fun i lo hi => back i lo (by simp at hi; omega))
  · exact stored_keep home.saved (fun i lo hi => back i (by omega) (by
      rw [savedWords_length,bwLen] at hi; omega))

/-! ### The seven sites -/

def siteSrcs : Site → List Src
  | .prime => [.basis,.scale]
  | .gamma => [.basis,.log]
  | .preprocess => [.basis,.scale,.log]
  | .root => [.zero,.basis,.log,.scale]
  | .firstTree | .secondTree => [.basis,.grid,.depth,.offset]
  | .terminal => [.basis,.log,.best]
  | _ => []

/-- The caller-owned marshalling text of a basic site. -/
def prepareText (site : Site) : Text := prepCode (siteSrcs site)

theorem siteSrcs_payload (a : Input) {site : Site} (mine : site.parent = .basic) (rem : ℕ)
    (bw log : List ℤ) :
    sitePayload a site (wordsQ (scaleOf a rem)) log bw =
      (siteSrcs site).flatMap (Src.words a rem bw log) := by
  cases site <;> simp only [Site.parent,reduceCtorEq] at mine <;>
    simp [sitePayload,siteSrcs,Src.words,List.append_assoc]

theorem siteSrcs_fine {a : Input} {site : Site} {log : List ℤ} (shape : LogShape a site log) :
    ∀ x ∈ siteSrcs site, x.fine a log := by
  intro x hx
  cases x <;> simp only [Src.fine] <;> try trivial
  all_goals cases site <;> simp [siteSrcs] at hx <;> simp only [LogShape] at shape <;> omega

theorem siteSrcs_length (site : Site) : (siteSrcs site).length ≤ 4 := by
  cases site <;> simp [siteSrcs]

/-- Words of the longest child packet of a basic site. -/
def payCap (a : Input) : ℕ := 4+2*(a.n*a.n)+2*a.n+gridLen a.n+logCap a

/-- Instructions of the longest marshalling path. -/
def prepCost (a : Input) : ℕ := 67+8*payCap a

theorem payload_le {a : Input} {site : Site} {rem : ℕ} {bw log : List ℤ}
    (bwLen : bw.length = 2*a.n) (cap : log.length ≤ logCap a) :
    ((siteSrcs site).flatMap (Src.words a rem bw log)).length ≤ payCap a := by
  have wl : (wordsB a.B).length = 1+2*(a.n*a.n) := by rw [wordsB_length,Nat.mul_assoc]
  have gl : gridLen a.n = 6+a.n+2*(a.n*a.n) := by rw [gridLen,Nat.mul_assoc]
  unfold payCap
  rw [gl] at *
  cases site <;> simp [siteSrcs,Src.words,wl,wordsQ,bwLen,gl] <;> omega

theorem prepare_path {a : Input} {w : Window} (fit : sized w a (treeDepth a.n+20) (seeded a))
    (site : Site) (rem : ℕ) (bw log : List ℤ) (m : Memory) (mine : site.parent = .basic)
    (pos : 0 < rem) (le : rem ≤ (grid a).length) (bwLen : bw.length = 2*a.n)
    (shape : LogShape a site log) (cap : log.length ≤ logCap a)
    (words : ∀ z ∈ sitePayload a site (wordsQ (scaleOf a rem)) log bw, bits z ≤ (w.env 0).width)
    (room : (kid a w).ptr+(sitePayload a site (wordsQ (scaleOf a rem)) log bw).length+1 ≤ w.hi)
    (home : Home a w (kid a w) rem bw log m) :
    ∃ u j, Steps w (prepareText site) m u j ∧ j ≤ prepCost a ∧ SameOutside (footprint w) m u ∧
      Staged w (kid a w) (seeded a) (savedWords a w (kid a w) rem bw log)
        (sitePayload a site (wordsQ (scaleOf a rem)) log bw) u := by
  rw [siteSrcs_payload a mine] at words room ⊢
  obtain ⟨u,st,same,staged⟩ := prep_path fit (siteSrcs site) pos le bwLen (siteSrcs_fine shape) cap
    words room home
  have h1 := payload_le (site := site) (rem := rem) bwLen cap
  have h2 := siteSrcs_length site
  exact ⟨u,_,st,by unfold prepCost; omega,same,staged⟩

end LinftySVP.Layered.Main.Impl.Basic
