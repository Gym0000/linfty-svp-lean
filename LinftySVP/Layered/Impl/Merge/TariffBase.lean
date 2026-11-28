import LinftySVP.Layered.Impl.Merge.Scalar
import LinftySVP.Layered.Impl.Merge.Powers
import LinftySVP.Layered.Impl.Merge.BitLength
import LinftySVP.Layered.Impl.Merge.Sequence

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Tariff
open Algorithm Structured Kit Model Constructors.Expressions
open Machine (Reg)
abbrev calls := Implementation.ClosureThreshold.calls

def head : Ops := [.add 91 40 80,.add 91 91 13]
def priceOps : Ops := [.const 92 (10^60),.mul 45 45 92]
def workOps : Ops := [.mul 44 44 42,.mul 44 44 45,.add 92 80 13]
def callOps : Ops := [.const 93 10000,.mul 92 92 93,.add 93 88 13,.mul 92 92 93,.add 93 40 13,
  .mul 94 15 90,.mul 94 94 93,.add 94 94 93,.add 94 94 44,.mul 94 92 94,.sub 94 94 13,.const 47 0]
def attemptOps : Ops := [.const 94 20,.add 47 47 40,.add 47 47 94,.const 92 40,.const 93 19]
def first : List Text := [block head,Machine.literalPower 45 91 128,block priceOps,Machine.literalPower 44 89 8,
  block workOps,Machine.literalPower 92 92 7,block callOps,Machine.addBits 47 94,block attemptOps]

def feeWrites : Finset ℕ := {44,45,47,91,92,93,94,213,215,216,ctl}

theorem log_pred (z : ℕ) (p : 0 < z) : (z-1).size = Nat.clog 2 z := by
  apply le_antisymm
  · apply Nat.size_le.mpr
    have h := Nat.le_pow_clog (by decide : 1 < 2) z
    omega
  · apply Nat.clog_le_of_le_pow
    have h := Nat.lt_size_self (z-1)
    omega

private theorem original_size (a : Input) : addressBits a.S ≤ Scalar.base a :=
  (Implementation.MatrixParsing.addressBits_le_value _).trans (by unfold Scalar.base; omega)

private theorem W (a : Input) : Implementation.ClosureThreshold.width a.n a.S ≤ Scalar.base a :=
  (Nat.le_add_right _ 2).trans (Scalar.threshold a)

private theorem head_run {w : Window} (a : Input) (m : Memory) (dim : m 40 = a.n) (size : m 80 = a.S)
    (one : m 13 = 1) (room : 256 < w.hi) (cap : 2^2*Scalar.base a ≤ (w.env 0).width) :
    let u := evalBlock head m
    Steps w (block head) m u 2 ∧ SameOutside ({91}:Finset ℕ) m u ∧ u 91 = (a.X : ℕ) := by
  have safe : safeBlock w head m := by
    apply Scalar.safe head m (Scalar.base a) (by simp [head,Scalar.allowed,Scalar.loweredOps,Named.Op.lower,ArithmeticOp])
      (by simp [head,Scalar.literals,Scalar.loweredOps,Named.Op.lower]) _ room (Scalar.positive _) cap
    intro i hi; rw [show Scalar.reads head = {40,80,13} by decide] at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact dim ▸ Scalar.address_le_base a
    · exact size ▸ original_size a
    · exact one ▸ Scalar.positive a
  exact ⟨Steps.block _ safe,evalBlock_frame (by simp [head,writesIn,Named.Op.lower,bank,Op.writeAddress]),
    by simp [head,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,one,dim,size,Input.X]⟩

private theorem price_run {w : Window} (a : Input) (m : Memory) (raw : m 45 = (a.X^128 : ℕ))
    (room : 256 < w.hi) (cap : 2^2*Scalar.base a ≤ (w.env 0).width) :
    let u := evalBlock priceOps m
    Steps w (block priceOps) m u 2 ∧ SameOutside ({45,92}:Finset ℕ) m u ∧ u 45 = (overhead a.n a.S : ℕ) := by
  have pe : overhead a.n a.S = 10^60*a.X^128 := rfl
  have h := (Implementation.ClosureThreshold.widths a.n a.S).price
  change addressBits (overhead a.n a.S) ≤ _ at h
  have bw := (Nat.size_le_size (Nat.le_mul_of_pos_left (a.X^128) (by decide : 0 < 10^60))).trans (pe ▸ h)
  have lit : bits (10^60:ℤ) ≤ Scalar.base a := (by decide : bits (10^60:ℤ) ≤ 200).trans (by
    have := Scalar.large a; unfold Scalar.base; omega)
  have safe : safeBlock w priceOps m := by
    apply Scalar.safe priceOps m (Scalar.base a) (by simp [priceOps,Scalar.allowed,Scalar.loweredOps,Named.Op.lower,ArithmeticOp])
      (by intro d z h; simp [priceOps,Scalar.loweredOps,Named.Op.lower] at h; obtain ⟨_,rfl⟩ := h; exact lit) _ room (Scalar.positive _) cap
    intro i hi; obtain rfl : i=45 := by simpa only [show Scalar.reads priceOps = {45} by decide,Finset.mem_singleton] using hi
    exact raw ▸ bw.trans (W a)
  refine ⟨Steps.block _ safe,evalBlock_frame (by simp [priceOps,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
  have ev : (evalBlock priceOps m) 45 = m 45 * (10^60:ℤ) := by simp [priceOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  rw [ev,raw,pe,Nat.cast_mul]
  rw [mul_comm]; rfl

theorem budget_eq (a : Input) : Wcap a.n a.S = ((2^h a.n)^8*3^a.n)*overhead a.n a.S := by
  change 3^a.n*2^(8*h a.n)*overhead a.n a.S = _
  rw [← pow_mul,Nat.mul_comm (h a.n) 8,Nat.mul_comm (2^(8*h a.n))]

private theorem work_run {w : Window} (a : Input) (m : Memory) (power : m 44 = ((2^h a.n)^8 : ℕ))
    (c : m 42 = (3^a.n : ℕ)) (fee : m 45 = (overhead a.n a.S : ℕ)) (size : m 80 = a.S) (one : m 13 = 1)
    (room : 256 < w.hi) (cap : 2^3*Scalar.base a ≤ (w.env 0).width) :
    let u := evalBlock workOps m
    Steps w (block workOps) m u 3 ∧ SameOutside ({44,92}:Finset ℕ) m u ∧
      u 44 = (Wcap a.n a.S : ℕ) ∧ u 92 = (a.S+1 : ℕ) := by
  have eqn := budget_eq a
  have fw := (Implementation.ClosureThreshold.widths a.n a.S).price
  have bw := (Implementation.ClosureThreshold.Wmax_width a.n a.S).trans (W a)
  have C : 0 < (3:ℕ)^a.n := by positivity
  have prod := Nat.le_mul_of_pos_right ((2^h a.n)^8*3^a.n) (Implementation.ClosureThreshold.price_pos a.n a.S)
  have le : (2^h a.n)^8*3^a.n ≤ Wcap a.n a.S := eqn.symm ▸ prod
  have safe : safeBlock w workOps m := by
    apply Scalar.safe workOps m (Scalar.base a) (by simp [workOps,Scalar.allowed,Scalar.loweredOps,Named.Op.lower,ArithmeticOp])
      (by simp [workOps,Scalar.literals,Scalar.loweredOps,Named.Op.lower]) _ room (Scalar.positive _) cap
    intro i hi; rw [show Scalar.reads workOps = {44,42,45,80,13} by decide] at hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact power ▸ (Nat.size_le_size ((Nat.le_mul_of_pos_right _ C).trans le)).trans bw
    · exact c ▸ (Nat.size_le_size ((Nat.le_mul_of_pos_left _ (by positivity)).trans le)).trans bw
    · exact fee ▸ fw.trans (W a)
    · exact size ▸ original_size a
    · exact one ▸ Scalar.positive a
  refine ⟨Steps.block _ safe,evalBlock_frame (by simp [workOps,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
  have ev : (evalBlock workOps m) 44 = m 44*m 42*m 45 ∧ (evalBlock workOps m) 92 = m 80+m 13 :=
    by simp [workOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  rw [ev.1,ev.2,power,c,fee,size,one,eqn]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,true_and]

private theorem call_safe_block (w : Window) (m : Memory) (B : ℕ) (wb : 14 ≤ B)
    (room : 256 < w.hi) (cap : 2^12*B ≤ (w.env 0).width)
    (s q N W n one three : ℤ) (a92 : m 92 = s) (a88 : m 88 = q) (a90 : m 90 = N)
    (a44 : m 44 = W) (a40 : m 40 = n) (a13 : m 13 = one) (a15 : m 15 = three)
    (bs : bits s ≤ B) (bq : bits q ≤ B) (bn : bits N ≤ B) (bW : bits W ≤ B) (bd : bits n ≤ B)
    (b1 : bits one ≤ B) (b3 : bits three ≤ B) : safeBlock w callOps m := by
  apply Scalar.safe callOps m B (by simp [callOps,Scalar.allowed,Scalar.loweredOps,Named.Op.lower,ArithmeticOp])
    (by intro d z hz; simp [callOps,Scalar.loweredOps,Named.Op.lower] at hz
        rcases hz with ⟨_,rfl⟩|⟨_,rfl⟩; exact (by decide : bits (10000:ℤ) ≤ 14).trans wb; exact Nat.zero_le _)
    _ room (by omega) cap
  intro i hi; rw [show Scalar.reads callOps = {92,88,90,44,40,13,15} by decide] at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all

private theorem seven_bits (a : Input) : ((a.S+1)^7).size ≤ Scalar.base a := by
  have big : (a.S+1)^7 ≤ Implementation.ClosureThreshold.scaleAllowance a.S :=
    Nat.le_mul_of_pos_left _ (by decide : 0 < 10000)
  have size : (Implementation.ClosureThreshold.scaleAllowance a.S).size ≤ Implementation.ClosureThreshold.width a.n a.S :=
    (Implementation.ClosureThreshold.widths a.n a.S).scales
  exact (Nat.size_le_size big).trans (size.trans (W a))

private theorem tenBits (a : Input) : 14 ≤ Scalar.base a := by unfold Scalar.base; omega

private theorem word {B : ℕ} (i : ℕ) (h : i.size ≤ B) : bits (i:ℤ) ≤ B := h

private theorem call_safe {w : Window} (a : Input) (m : Memory) (s7 : m 92 = ((a.S+1)^7 : ℕ))
    (dim : m 40 = a.n) (q : m 88 = (Q a.n : ℕ)) (num : m 90 = (N a.n : ℕ)) (budget : m 44 = (Wcap a.n a.S : ℕ))
    (one : m 13 = 1) (three : m 15 = 3) (reg : 256 < w.hi) (width : 2^12*Scalar.base a ≤ (w.env 0).width) :
    safeBlock w callOps m := by

  have h := Implementation.ClosureThreshold.widths a.n a.S
  have wb := tenBits a
  exact call_safe_block w m (Scalar.base a) wb reg width (↑((a.S+1)^7:ℕ)) (↑(Q a.n)) (↑(N a.n)) (↑(Wcap a.n a.S)) (↑a.n) 1 3 s7 q num budget dim one three
    (word _ (seven_bits a)) (word _ (h.nodes.trans (W a))) (word _ (h.intensity.trans (W a))) (word _ (h.workCap.trans (W a)))
    (word _ (Scalar.address_le_base a)) ((by decide : bits (1:ℤ) ≤ 14).trans wb) ((by decide : bits (3:ℤ) ≤ 14).trans wb)

private theorem call_eval (m : Memory) :
    (evalBlock callOps m) 94 =
      m 92*10000*(m 88+m 13)*(m 15*m 90*(m 40+m 13)+(m 40+m 13)+m 44)-m 13 ∧
      (evalBlock callOps m) 47 = 0 := by
  simp [callOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

private theorem call_formula (S7 Q' N' W' n : ℕ) (h : 0 < 10000*S7*(Q'+1)*(W'+3*N'*(n+1)+n+1)) :
    (S7:ℤ)*10000*(Q'+1)*(3*N'*(n+1)+(n+1)+W')-1 =
      (↑(10000*S7*(Q'+1)*(W'+3*N'*(n+1)+n+1)-1) : ℤ) := by
  rw [Nat.cast_sub h]
  push_cast
  ring

private theorem call_writes (m : Memory) : writesIn ({92,93,94,47} : Finset ℕ) callOps m := by
  simp [callOps,writesIn,Named.Op.lower,bank,Op.writeAddress]

private theorem calls_run {w : Window} (a : Input) (m : Memory) (s7 : m 92 = ((a.S+1)^7 : ℕ))
    (dim : m 40 = a.n) (q : m 88 = (Q a.n : ℕ)) (num : m 90 = (N a.n : ℕ)) (budget : m 44 = (Wcap a.n a.S : ℕ))
    (one : m 13 = 1) (three : m 15 = 3) (reg : 256 < w.hi) (width : 2^12*Scalar.base a ≤ (w.env 0).width) :
    let u := evalBlock callOps m
    Steps w (block callOps) m u 12 ∧ SameOutside ({92,93,94,47}:Finset ℕ) m u ∧
      u 94 = (calls a.n a.S-1 : ℕ) ∧ u 47 = 0 := by
  have safe := call_safe a m s7 dim q num budget one three reg width
  obtain ⟨val,zero⟩ := call_eval m
  refine ⟨Steps.block _ safe,evalBlock_frame (call_writes m),?_,zero⟩
  rw [val,s7,dim,q,num,budget,one,three]
  exact call_formula ((a.S+1)^7) (Q a.n) (N a.n) (Wcap a.n a.S) a.n
    (Implementation.ClosureThreshold.calls_pos a.n a.S)

private theorem attempt_safe_block (w : Window) (m : Memory) (B : ℕ) (large : 6 ≤ B)
    (room : 256 < w.hi) (cap : 2^5*B ≤ (w.env 0).width) (bits1 : bits (m 47) ≤ B)
    (bits2 : bits (m 40) ≤ B) : safeBlock w attemptOps m := by
  apply Scalar.safe attemptOps m B (by simp [attemptOps,Scalar.allowed,Scalar.loweredOps,Named.Op.lower,ArithmeticOp])
    (by intro d z hz; simp [attemptOps,Scalar.loweredOps,Named.Op.lower] at hz
        rcases hz with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> exact (by decide : _ ≤ 6).trans large)
    _ room (by omega) cap
  intro i hi; rw [show Scalar.reads attemptOps = {47,40} by decide] at hi
  rcases Finset.mem_insert.mp hi with rfl|eq
  · exact bits1
  · obtain rfl := Finset.mem_singleton.mp eq; exact bits2

private theorem log_bits (a : Input) : (calls a.n a.S-1).size.size ≤ Scalar.base a := by
  have v : (calls a.n a.S-1).size ≤ (calls a.n a.S).size := Nat.size_le_size (Nat.sub_le ..)
  have h : (calls a.n a.S).size ≤ Implementation.ClosureThreshold.width a.n a.S :=
    Implementation.ClosureThreshold.calls_width a.n a.S
  have sz (i : ℕ) : i.size ≤ i := Nat.size_le.mpr Nat.lt_two_pow_self
  exact (sz _).trans (v.trans (h.trans (W a)))

private theorem attempt_safe {w : Window} (a : Input) (m : Memory) (log : m 47 = ((calls a.n a.S-1).size : ℕ))
    (dim : m 40 = a.n) (reg : 256 < w.hi) (width : 2^5*Scalar.base a ≤ (w.env 0).width) :
    safeBlock w attemptOps m := by

  exact attempt_safe_block w m (Scalar.base a) ((by decide : 6 ≤ 14).trans (tenBits a)) reg width
    (log.symm ▸ word _ (log_bits a)) (dim.symm ▸ word _ (Scalar.address_le_base a))

private theorem attempt_eval (m : Memory) : (evalBlock attemptOps m) 47 = m 47+m 40+20 ∧
    (evalBlock attemptOps m) 92 = 40 ∧ (evalBlock attemptOps m) 93 = 19 := by
  simp [attemptOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]

private theorem attempt_writes (m : Memory) : writesIn ({47,92,93,94}:Finset ℕ) attemptOps m := by
  simp [attemptOps,writesIn,Named.Op.lower,bank,Op.writeAddress]

private theorem attempts_run {w : Window} (a : Input) (m : Memory) (log : m 47 = ((calls a.n a.S-1).size : ℕ))
    (dim : m 40 = a.n) (reg : 256 < w.hi) (width : 2^5*Scalar.base a ≤ (w.env 0).width) :
    let u := evalBlock attemptOps m
    Steps w (block attemptOps) m u 5 ∧ SameOutside ({47,92,93,94}:Finset ℕ) m u ∧
      u 47 = (attempts a.n a.S : ℕ) ∧ u 92 = 40 ∧ u 93 = 19 := by
  have safe := attempt_safe a m log dim reg width
  obtain ⟨v,x,y⟩ := attempt_eval m
  refine ⟨Steps.block _ safe,evalBlock_frame (attempt_writes m),?_,x,y⟩
  rw [v,log,dim]
  have cl : (calls a.n a.S-1).size = Nat.clog 2 (calls a.n a.S) :=
    log_pred _ (Implementation.ClosureThreshold.calls_pos a.n a.S)
  have law : attempts a.n a.S = Nat.clog 2 (calls a.n a.S)+a.n+20 :=
    Implementation.ClosureThreshold.attempts_eq a.n a.S
  rw [cl,law]; push_cast; rfl

end LinftySVP.Layered.Main.Impl.Merge.Tariff
