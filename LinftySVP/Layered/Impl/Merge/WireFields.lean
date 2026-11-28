import LinftySVP.Layered.Impl.Merge.WireFacts
import LinftySVP.Layered.Impl.Merge.Powers
import LinftySVP.Layered.Impl.Merge.Mixed

/-! Decode both list cursors and the exact scale and node level from the
packet. The succeeding radius loop multiplies the unreduced words by 20/19
once per level. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.WireFields
open Algorithm Structured Kit Model
open Machine (Reg)

def fields : Ops := [.mul 82 40 40,.const 83 4,.mul 82 82 83,.add 82 82 40,.add 82 82 83,
  .add 82 82 0,.load 51 82,.add 82 82 13,.load 52 82,.add 82 82 15,.load 83 82,.add 82 82 13,
  .load 56 82,.add 55 82 13,.mul 41 40 14,.mul 84 41 56,.add 84 55 84,.load 58 84,.add 57 84 13]
def fieldsWrites : Finset ℕ := {41,51,52,55,56,57,58,82,83,84}

structure Parsed (w : Window) (n l r j : ℕ) (ell : ℚ) (m : Memory) : Prop where
  num : m 51 = ell.num
  den : m 52 = ell.den
  level : m 83 = j
  leftCount : m 56 = l
  left : m 55 = (Empty.leftAddr w n+1 : ℕ)
  rightCount : m 58 = r
  right : m 57 = (Empty.rightAddr w n l+1 : ℕ)
  stride : m 41 = (2*n : ℕ)

private def fieldTrace (w : Window) (n l r j e p q : ℕ) (ell : ℚ) : List Mixed.Line :=
  let A := n*n*4+n+4
  [.small (.mul 82 40 40 n n),.small (.lit 83 4),.small (.mul 82 82 83 (n*n) 4),.small (.add 82 82 40 (n*n*4) n),
   .small (.add 82 82 83 (n*n*4+n) 4),.small (.add 82 82 0 A w.ptr),.word (.load 51 82 e ell.num),
   .small (.add 82 82 13 e 1),.word (.load 52 82 (e+1) ell.den),.small (.add 82 82 15 (e+1) 3),
   .word (.load 83 82 (e+4) j),.small (.add 82 82 13 (e+4) 1),.small (.load 56 82 (e+5) l),
   .small (.add 55 82 13 (e+5) 1),.small (.mul 41 40 14 n 2),.small (.mul 84 41 56 (n*2) l),
   .small (.add 84 55 84 p (n*2*l)),.small (.load 58 84 q r),.small (.add 57 84 13 q 1)]

theorem read {w : Window} {a d j xs ys} (m : Memory) (packet : PacketData w (Request.merge (a := a) d j xs ys).payload m)
    (dim : m 40 = a.n) (one : m 13 = 1) (two : m 14 = 2) (three : m 15 = 3)
    (numW : bits d.ell.num ≤ (w.env 0).width) (denW : d.ell.den.size ≤ (w.env 0).width)
    (jWidth : j.size ≤ (w.env 0).width) :
    let z := evalBlock fields m
    Steps w (block fields) m z 19 ∧ SameOutside fieldsWrites m z ∧
      Parsed w a.n xs.length ys.length j d.ell z := by
  let n := a.n
  let l := xs.length
  let r := ys.length
  let e := w.ptr+(n*n*4+n+4)
  let p := e+6
  let q := p+n*2*l
  have fx := Empty.packet_layout packet
  have hh := WireFacts.header packet
  have num : m e = d.ell.num := by convert hh.num using 2 <;> dsimp [e,n] <;> ring
  have den : m (e+1) = d.ell.den := by convert hh.den using 2 <;> dsimp [e,n] <;> ring
  have level : m (e+4) = j := by convert hh.level using 2 <;> dsimp [e,n] <;> ring
  have L : Empty.leftAddr w n = e+5 := by simp [Empty.leftAddr,Empty.leftIndex,e] <;> ring
  have R : Empty.rightAddr w n l = q := by simp only [Empty.rightAddr,L,p,q]
  have L' : Empty.leftAddr w a.n = e+5 := L
  have R' : Empty.rightAddr w a.n xs.length = q := R
  have right : m q = r := R ▸ fx.right
  have room : q+1+2*n*r ≤ w.hi := R ▸ fx.room
  have bankRoom : 256 < w.ptr := by have := w.above; omega
  have high : 256 < e := by dsimp [e]; omega
  have inside : e+6 ≤ q := Nat.le_add_right ..
  have npos : 0 < n := a.valid.1
  have lb := Nat.le_mul_of_pos_left l (show 0 < n*2 by omega)
  have rb := Nat.le_mul_of_pos_left r (show 0 < 2*n by omega)
  have nSq : n ≤ n*n := Nat.le_mul_of_pos_left _ npos
  have bound : w.ptr+(n*n*4+n+4)+6+(n*2)*l < w.hi := (by omega)
  have base := packet.base
  let tr := fieldTrace w n l r j e p q d.ell
  have ep : n*n*4+n+4+w.ptr = e := Nat.add_comm ..
  have qEq : p+n*2*l = q := rfl
  have pEq : e+5+1 = p := by dsimp [p] <;> omega
  have nReg : m 40 = (n : ℤ) := dim
  have denW' : addressBits d.ell.den ≤ _ := denW
  have jW : addressBits j ≤ _ := jWidth
  have good : Mixed.valid w fieldsWrites tr m := by
    simp [tr,fieldTrace,Mixed.valid,Mixed.Line.put,Mixed.Line.legal,Words.Instruction.legal,
      Words.Instruction.put,Words.Instruction.dest,Words.Instruction.value,Signed.Line.allowed,Signed.Line.put,
      Signed.Line.dest,Signed.Line.value,Finsupp.update_apply,fieldsWrites,nReg,base,one,two,three,ep,pEq,
      (by omega),(by omega),qEq,num,den,level,(L ▸ fx.left),right,denW',numW,jW] <;>
      (repeat' apply And.intro) <;> first | assumption | rfl | omega | ((repeat' split) <;> first | omega | assumption)
  obtain ⟨safe,fr,mem⟩ := Mixed.trace (by omega) good
  change evalBlock fields m = _ at mem
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_⟩
  constructor <;> rw [mem] <;>
    simp [tr,fieldTrace,Mixed.replay,Mixed.Line.put,Words.Instruction.put,Words.Instruction.dest,
      Words.Instruction.value,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Finsupp.update_apply,L,R,L',R',p,q] <;> ring

abbrev multiply : Ops := [.mul 51 51 85,.mul 52 52 86]
def radiusWrites : Finset ℕ := {51,52,83,ctl}

/-- At the bottom of this countdown the radius is the one used for x-y. -/
theorem scale_loop {w : Window} (a : Input) (ell : ℚ) (total : ℕ) (m : Memory) (start k : ℕ)
    (sum : start+k = total) (num : m 51 = ((WireFacts.radius a ell start).num : ℕ))
    (den : m 52 = ((WireFacts.radius a ell start).den : ℕ)) (count : m 83 = k)
    (one : m 13 = 1) (twenty : m 85 = 20) (nineteen : m 86 = 19) (room : 256 < w.hi)
    (counter : total.size ≤ (w.env 0).width)
    (bound : ∀ i ≤ total, (WireFacts.radius a ell i).num.size ≤ (w.env 0).width ∧
      (WireFacts.radius a ell i).den.size ≤ (w.env 0).width) :
    ∃ z, Steps w (Machine.countdown 83 (block multiply)) m z (6*k+3) ∧ SameOutside radiusWrites m z ∧
      z 51 = ((WireFacts.radius a ell total).num : ℕ) ∧ z 52 = ((WireFacts.radius a ell total).den : ℕ) := by
  induction k generalizing m start with
  | zero =>
    have done := Steps.whileDone (r := (83:Reg)) (body := .seq (block multiply) (.atom (.sub 83 83 13))) (m := m)
      (by change ¬0 < m 83; omega) room (by change bits (m 83) ≤ _; rw [count]; exact Nat.zero_le _)
    exact ⟨_,done,(SameOutside.refl _ m).update (by decide) 1,by
      simpa [show ctl = 256 from rfl,Finsupp.update_apply,show total=start by omega] using And.intro num den⟩
  | succ k ih =>
    let r := WireFacts.radius a ell start
    have h := bound start (by omega)
    have nW : addressBits r.num ≤ _ := h.1
    have dW : addressBits r.den ≤ _ := h.2
    have nReg : m 51 = (r.num:ℤ) := num
    have dReg : m 52 = (r.den:ℤ) := den
    have w20 : bits (20:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 20 ≤ w.hi)
    have w19 : bits (19:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 19 ≤ w.hi)
    have wo : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
    have kw : bits ((k:ℤ)+1) ≤ (w.env 0).width := by
      rw [← Nat.cast_one (R := ℤ),← Nat.cast_add]; exact (Nat.size_le_size (by omega : k+1 ≤ total)).trans counter
    let u := evalBlock multiply m
    have safe : safeBlock w multiply m := by
      simp [multiply,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,Finsupp.update_apply,operands,
        memoryAddresses,nReg,dReg,twenty,nineteen,nW,dW,w20,w19]; omega
    have f : SameOutside ({51,52}:Finset ℕ) m u := evalBlock_frame (ops := multiply)
      (by simp [multiply,writesIn,Named.Op.lower,bank,Op.writeAddress])
    have cx := (f 83 (by decide)).trans count
    have ou := (f 13 (by decide)).trans one
    have dec := Steps.atom (w := w) (m := u) (.sub (83:Reg) 83 13) (by simp [Named.Op.lower]) (by
      simp [safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses,cx,ou,kw,wo]; omega)
    have decr : Steps w (.atom (.sub 83 83 13)) u (u.update 83 k) 1 :=
      by simpa [Named.Op.lower,bank,Op.eval,cx,ou] using dec
    let t := (u.update 83 (k:ℤ)).update ctl 1
    have first : SameOutside radiusWrites m t := ((f.mono (by decide)).update (by decide) _).update (by decide) _
    obtain ⟨nn,dd⟩ := WireFacts.radius_next a ell start
    have st : t 51 = ((WireFacts.radius a ell (start+1)).num : ℕ) ∧ t 52 = ((WireFacts.radius a ell (start+1)).den : ℕ) := by
      simp [t,u,multiply,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,show ctl = 256 from rfl,
        num,den,twenty,nineteen,nn,dd]
    obtain ⟨z,rest,fr,out⟩ := ih t (start+1) (by omega) st.1 st.2
      (by simp [t,Finsupp.update_apply,show ctl = 256 from rfl]) ((first 13 (by decide)).trans one)
      ((first 85 (by decide)).trans twenty) ((first 86 (by decide)).trans nineteen)
    have run := Steps.whileMore (r := (83:Reg)) (m := m) (by change 0 < m 83; omega) room
      (by change bits (m 83) ≤ _; simpa [count] using kw) ((Steps.block _ safe).seq decr) rest
    exact ⟨_,by rw [show 6*(k+1)+3 = 1+(2+1)+2+(6*k+3) by omega]; exact run,first.trans fr,out⟩

end LinftySVP.Layered.Main.Impl.Merge.WireFields
