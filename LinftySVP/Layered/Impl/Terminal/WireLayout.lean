import LinftySVP.Layered.Impl.Terminal.FirstGuard
import LinftySVP.Layered.Impl.Merge.Signed

/-! Compute and read the original terminal packet's modulus and two lengths.
The modulus is a payload word; its bit width suffices at any window address. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Layout
open Algorithm Structured Model Kit
set_option maxHeartbeats 650000

def mat (n : ℕ) := 2*(n*n)+1
def stride (n : ℕ) := 2*n
def prime (w : Window) (n : ℕ) := w.ptr+1+mat n
def digits (w : Window) (n : ℕ) := prime w n+1
def ell (w : Window) (n : ℕ) := digits w n+n+mat n
def center (w : Window) (n : ℕ) := ell w n+4

theorem mat_length (a : Input) : (wordsB a.B).length=mat a.n := by rw [basis_length]; unfold mat; ring
theorem left_addr (w : Window) (n : ℕ) : center w n+stride n = Packet.leftPtr w n := by
  unfold center ell digits prime mat stride Packet.leftPtr
  ring

def wireStart : Ops := [.mul 150 40 40,.mul 151 Machine.two 40,.mul 152 Machine.two 150,.add 152 152 Machine.one,
  .add 153 0 Machine.one,.add 153 153 152]
def getPrime : Ops := [.load 154 153]
def locate : Ops := [.add 155 153 Machine.one,.add 156 155 40,.add 156 156 152,.const 157 4,
  .add 158 156 157,.add 159 158 151,.load 160 159,.add 161 159 Machine.one,
  .mul 162 151 160,.add 162 161 162,.load 163 162,.add 164 162 Machine.one,.add 165 160 163]
def wireOps := wireStart ++ getPrime ++ locate
def reg (i : ℕ) : Finset ℕ := Finset.Icc i 165

structure Wire (w : Window) (n p l r : ℕ) (m : Memory) : Prop where
  square : m 150=((n*n : ℕ) : ℤ)
  width : m 151=(stride n : ℤ)
  basisWords : m 152=(mat n : ℤ)
  modulus : m 154=(p : ℤ)
  rawDigits : m 155=(digits w n : ℤ)
  ell : m 156=(Layout.ell w n : ℤ)
  origin : m 158=(center w n : ℤ)
  leftCount : m 160=(l : ℤ)
  leftRows : m 161=((Packet.leftPtr w n+1 : ℕ) : ℤ)
  rightCount : m 163=(r : ℤ)
  rightRows : m 164=((Packet.rightPtr w n l+1 : ℕ) : ℤ)
  total : m 165=((l+r : ℕ) : ℤ)

local macro "wire_trace" : tactic => `(tactic|
  (simp (config := {failIfUnchanged := false}) (disch := omega) [Merge.Words.valid,Merge.Words.Instruction.legal,
    Merge.Words.Instruction.put,Merge.Words.Instruction.dest,Merge.Words.Instruction.value,Merge.Words.replay,
    Finsupp.update_apply,reg, *] <;> (repeat' apply And.intro) <;>
    first | assumption | rfl | omega | ((repeat' split) <;> first | omega | rfl | assumption) | skip))

private theorem starting {w : Window} {n : ℕ} {m : Memory}
    (base : m 0 = w.ptr) (one : m 241=1) (two : m 242=2) (dim : m 40=n) (cap : prime w n < w.hi) :
    let u := evalBlock wireStart m
    Steps w (block wireStart) m u 6 ∧ SameOutside (Finset.Icc 150 153) m u ∧
      u 150=((n*n : ℕ) : ℤ) ∧ u 151=(stride n : ℤ) ∧ u 152=(mat n : ℤ) ∧ u 153=(prime w n : ℤ) := by
  have above := w.above
  have nle : n ≤ n*n := by cases n with | zero => decide | succ n => exact Nat.le_mul_of_pos_left _ (by omega)
  have bound : w.ptr+1+(2*(n*n)+1) < w.hi := cap
  let tr : List Merge.Words.Instruction := [.mul 150 40 40 n n,.mul 151 242 40 2 n,.mul 152 242 150 2 (n*n),
    .add 152 152 241 (2*(n*n)) 1,.add 153 0 241 w.ptr 1,.add 153 153 152 (w.ptr+1) (mat n)]
  have ok : Merge.Words.valid w (Finset.Icc 150 153) tr m := by unfold tr mat; wire_trace
  obtain ⟨s,f,e⟩ := Merge.Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w wireStart m at s
  change writesIn (Finset.Icc 150 153) wireStart m at f
  change evalBlock wireStart m = _ at e
  refine ⟨Steps.block _ s,evalBlock_frame f,?_⟩
  rw [e]; unfold tr stride prime mat; wire_trace

private theorem load_prime {w : Window} {m : Memory} {addr p : ℕ} (ptr : m 153=addr) (read : m addr=p)
    (room : addr < w.hi) (regRoom : 256 < w.hi) (wide : bits (p : ℤ) ≤ (w.env 0).width) :
    let u := evalBlock getPrime m
    Steps w (block getPrime) m u 1 ∧ SameOutside ({154}:Finset ℕ) m u ∧ u 154=(p : ℤ) := by
  let tr : List Merge.Signed.Line := [.load 154 153 addr p]
  change addressBits p ≤ (w.env 0).width at wide
  have ok : Merge.Signed.valid w {154} tr m := by
    simp [tr,Merge.Signed.valid,Merge.Signed.Line.allowed,Merge.Signed.Line.dest,ptr,read,room,wide]
  obtain ⟨s,f,e⟩ := Merge.Signed.trace regRoom ok
  change safeBlock w getPrime m at s
  change writesIn {154} getPrime m at f
  change evalBlock getPrime m = _ at e
  refine ⟨Steps.block _ s,evalBlock_frame f,?_⟩
  rw [e]; simp [tr,Merge.Signed.replay,Merge.Signed.Line.put,Merge.Signed.Line.dest,Merge.Signed.Line.value]

structure Counts (w : Window) (n l r : ℕ) (m : Memory) : Prop where
  digits : m 155=(Layout.digits w n : ℤ)
  ell : m 156=(Layout.ell w n : ℤ)
  center : m 158=(Layout.center w n : ℤ)
  leftCount : m 160=(l : ℤ)
  leftRows : m 161=((Packet.leftPtr w n+1 : ℕ) : ℤ)
  rightCount : m 163=(r : ℤ)
  rightRows : m 164=((Packet.rightPtr w n l+1 : ℕ) : ℤ)
  total : m 165=((l+r : ℕ) : ℤ)

private theorem locate_counts {w : Window} {n l r : ℕ} {m : Memory}
    (pm : m 153=(prime w n : ℤ)) (len : m 152=(mat n : ℤ)) (width : m 151=(stride n : ℤ))
    (one : m 241=1) (dim : m 40=n) (left : m (Packet.leftPtr w n)=l) (right : m (Packet.rightPtr w n l)=r)
    (top : Packet.rightPtr w n l+1 ≤ w.hi) (rs : r ≤ w.hi) (ls : l ≤ w.hi) :
    let u := evalBlock locate m
    Steps w (block locate) m u 13 ∧ SameOutside (reg 155) m u ∧ Counts w n l r u := by
  let x := Packet.leftPtr w n
  let y := Packet.rightPtr w n l
  have above := w.above
  have start : 257 < prime w n := by unfold prime; omega
  have lx : center w n+stride n=x := left_addr w n
  have ry : x+1+stride n*l=y := by dsimp [x,y,Packet.rightPtr,stride]; omega
  have endY : y+1 ≤ w.hi := top
  have dp : digits w n=prime w n+1 := rfl
  have ep : ell w n=digits w n+n+mat n := rfl
  have zp : center w n=ell w n+4 := rfl
  have lxRead : m x=l := left
  have ryRead : m y=r := right
  let tr : List Merge.Words.Instruction := [.add 155 153 241 (prime w n) 1,.add 156 155 40 (digits w n) n,
    .add 156 156 152 (digits w n+n) (mat n),.lit 157 4,.add 158 156 157 (ell w n) 4,
    .add 159 158 151 (center w n) (stride n),.load 160 159 x l,.add 161 159 241 x 1,
    .mul 162 151 160 (stride n) l,.add 162 161 162 (x+1) (stride n*l),.load 163 162 y r,
    .add 164 162 241 y 1,.add 165 160 163 l r]
  have ok : Merge.Words.valid w (reg 155) tr m := by unfold tr; wire_trace
  obtain ⟨safe,wrote,e⟩ := Merge.Words.trace (show ctl < w.hi by change 256 < _; omega) ok
  change safeBlock w locate m at safe
  change writesIn (reg 155) locate m at wrote
  change evalBlock locate m = _ at e
  refine ⟨Steps.block _ safe,evalBlock_frame wrote,?_⟩
  constructor <;> rw [e] <;> unfold tr <;> wire_trace

theorem modulus_word {a : Input} {w m d z xs ys b}
    (p : PacketData w (Request.terminal (a := a) d z xs ys b).payload m) :
    m (prime w a.n)=(d.gamma.p : ℤ) := by
  have g := Packet.right (Packet.left (Packet.left (Packet.left (Packet.left p.word))))
  rw [mat_length] at g
  exact Packet.head g

theorem wire_path {a : Input} {w m d z xs ys b}
    (data : PacketData w (Request.terminal (a := a) d z xs ys b).payload m)
    (sz : sized w a 8 (Request.terminal (a := a) d z xs ys b).payload)
    (wide : (Request.terminal (a := a) d z xs ys b).widthOK) (dim : m 40=a.n) (one : m 241=1) (two : m 242=2) :
    let u := evalBlock wireOps m
    Steps w (block wireOps) m u 20 ∧ SameOutside (reg 150) m u ∧ Wire w a.n d.gamma.p xs.length ys.length u := by
  have layout := Packet.read data
  have above := w.above
  have endR : Packet.rightPtr w a.n xs.length+1 ≤ w.hi := by
    have k := layout.room; unfold Packet.bestPtr at k; omega
  have regRoom : 256 < w.hi := by have := data.room; omega
  have lx := left_addr w a.n
  have fit : prime w a.n < w.hi := by
    unfold center ell digits at lx
    unfold Packet.rightPtr at endR
    omega
  have hgt : 256 < prime w a.n := by unfold prime; omega
  obtain ⟨init,fi,square,width,length,ptr⟩ := starting data.base one two dim fit
  have inp := modulus_word data
  have member : (d.gamma.p : ℤ) ∈ gridWords d := List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have body : (d.gamma.p : ℤ) ∈ (Request.terminal (a := a) d z xs ys b).payload :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ member))))
  have wd := (wide _ body).trans ((payload_fits_word a).trans (sz.2.trans (show w.width ≤ (w.env 0).width by simp [Window.env]; omega)))
  obtain ⟨load,fl,key⟩ := load_prime ptr ((fi _ (by simp; omega)).trans inp) fit regRoom wd
  have f := fi.union_trans fl
  have keep (q : ℕ) (lo : 256 < q) := f q (by simp; omega)
  have ll : 256 < Packet.leftPtr w a.n := by unfold Packet.leftPtr; omega
  have rr : 256 < Packet.rightPtr w a.n xs.length := by unfold Packet.rightPtr; omega
  have totals : xs.length+ys.length ≤ w.hi := by
    have k := data.room
    rw [payload_length] at k
    have s : 0 < 2*a.n := Nat.mul_pos (by decide) a.valid.1
    have area := Nat.le_mul_of_pos_left (xs.length+ys.length) s
    unfold dataWords at k
    omega
  obtain ⟨endRun,fe,records⟩ := locate_counts ((fl 153 (by decide)).trans ptr) ((fl 152 (by decide)).trans length)
    ((fl 151 (by decide)).trans width) ((f 241 (by decide)).trans one) ((f 40 (by decide)).trans dim)
    ((keep _ ll).trans layout.lhs) ((keep _ rr).trans layout.rhs) endR (by omega) (by omega)
  have actual := Merge.Sequence.blocks (wireStart++getPrime) locate (Merge.Sequence.blocks wireStart getPrime init load) endRun
  have exactEval : evalBlock wireOps m = evalBlock locate (evalBlock getPrime (evalBlock wireStart m)) := by rw [wireOps,Merge.Signed.eval_append,Merge.Signed.eval_append]
  rw [exactEval]
  exact ⟨actual,((fi.union_trans fl).union_trans fe).mono (by decide),
    ⟨(fe 150 (by decide)).trans ((fl 150 (by decide)).trans square),
     (fe 151 (by decide)).trans ((fl 151 (by decide)).trans width),
     (fe 152 (by decide)).trans ((fl 152 (by decide)).trans length),(fe 154 (by decide)).trans key,
     records.digits,records.ell,records.center,records.leftCount,records.leftRows,records.rightCount,records.rightRows,records.total⟩⟩

end LinftySVP.Layered.Main.Impl.Terminal.Layout
