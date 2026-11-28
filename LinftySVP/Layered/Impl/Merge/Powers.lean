import LinftySVP.Layered.Impl.Merge.Signed

/-! Finite square-and-multiply certificates for the literal exponents in C8,
and repeated multiplication for input-dependent exponents. Neither inserts a
value derived from the request as a RAM literal. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Powers
open Algorithm Structured Kit
open Machine (Reg)

inductive Action | take | square deriving DecidableEq
def actions : List Bool → List Action
  | [] => []
  | b::bs => (if b then [.take] else []) ++ (if bs.isEmpty then [] else [.square]) ++ actions bs

def instructions (dst : Reg) : List Action → Ops
  | [] => []
  | .take::xs => .mul dst dst 213 :: instructions dst xs
  | .square::xs => .mul 213 213 213 :: instructions dst xs

def endExp : List Action → ℕ → ℕ → ℕ
  | [], a, _ => a
  | .take::xs, a, b => endExp xs (a+b) b
  | .square::xs, a, b => endExp xs a (b+b)

def bounded (limit : ℕ) : List Action → ℕ → ℕ → Bool
  | [], a, b => decide (a ≤ limit ∧ b ≤ limit)
  | .take::xs, a, b => decide (a ≤ limit ∧ b ≤ limit) && bounded limit xs (a+b) b
  | .square::xs, a, b => decide (a ≤ limit ∧ b ≤ limit) && bounded limit xs a (b+b)

def literals : List ℕ := [3,5,10,128,8,7,94,2048]
private theorem schedule (dst base : Reg) (e : ℕ) (he : e ∈ literals) :
    Machine.literalPower dst base e = block ([Machine.mov 213 base,.const dst 1] ++ instructions dst (actions e.bits)) ∧
      bounded e (actions e.bits) 0 1 = true ∧ endExp (actions e.bits) 0 1 = e ∧
      (actions e.bits).length ≤ 12 := by
  simp only [literals,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,by decide,by decide,by decide⟩

private theorem squares (w : Window) (dst : Reg) (diff : dst.val ≠ 213) (base e : ℕ)
    (width : ∀ i ≤ e, (base^i).size ≤ (w.env 0).width) (room : 256 < w.hi) (xs : List Action)
    (a b : ℕ) (m : Memory) (small : bounded e xs a b = true) (acc : m dst.val = (base^a : ℕ))
    (pow : m 213 = (base^b : ℕ)) :
    let ops := instructions dst xs
    safeBlock w ops m ∧ writesIn {dst.val,213} ops m ∧
      (evalBlock ops m) dst.val = (base^(endExp xs a b) : ℕ) := by
  induction xs generalizing a b m with
  | nil => exact ⟨trivial,trivial,acc⟩
  | cons op xs ih =>
    have dr := dst.isLt
    cases op with
    | take =>
      obtain ⟨⟨ha,hb⟩,tail⟩ := (show (a ≤ e ∧ b ≤ e) ∧ bounded e xs (a+b) b = true by simpa [bounded] using small)
      let u := m.update dst.val (↑(base^(a+b)) : ℤ)
      have stay : u 213 = (base^b : ℕ) := by simp [u,Finsupp.update_apply,Ne.symm diff,pow]
      obtain ⟨s,f,v⟩ := ih (a+b) b u tail (by simp [u]) stay
      have aw : addressBits (base^a) ≤ _ := width a ha
      have bw : addressBits (base^b) ≤ _ := width b hb
      have state : ((Named.Op.mul dst dst (213 : Reg)).lower bank 0).eval m false = u := by
        simp [u,Named.Op.lower,bank,Op.eval,acc,pow,pow_add]
      have aw' : bits ((base:ℤ)^a) ≤ (w.env 0).width := by rw [← Nat.cast_pow]; exact width _ ha
      have bw' : bits ((base:ℤ)^b) ≤ (w.env 0).width := by rw [← Nat.cast_pow]; exact width _ hb
      simp only [instructions,safeBlock,writesIn,evalBlock,endExp,state]
      refine ⟨⟨by simp [Named.Op.lower],?_,s⟩,⟨by simp [Named.Op.lower,bank,Op.writeAddress],f⟩,v⟩
      simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,pow,acc,aw',bw']; omega
    | square =>
      obtain ⟨⟨ha,hb⟩,tail⟩ := (show (a ≤ e ∧ b ≤ e) ∧ bounded e xs a (b+b) = true by simpa [bounded] using small)
      let u := m.update 213 (↑(base^(b+b)) : ℤ)
      obtain ⟨s,f,v⟩ := ih a (b+b) u tail (by simp [u,Finsupp.update_apply,diff,acc]) (by simp [u])
      have bw : addressBits (base^b) ≤ _ := width b hb
      have state : ((Named.Op.mul (213:Reg) 213 213).lower bank 0).eval m false = u := by
        simp [u,Named.Op.lower,bank,Op.eval,pow,pow_add]
      have bw' : bits ((base:ℤ)^b) ≤ (w.env 0).width := by rw [← Nat.cast_pow]; exact width _ hb
      simp only [instructions,safeBlock,writesIn,evalBlock,endExp,state]
      refine ⟨⟨by simp [Named.Op.lower],?_,s⟩,⟨by simp [Named.Op.lower,bank,Op.writeAddress],f⟩,v⟩
      simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,pow,bw']; omega

theorem literal {w : Window} {m : Memory} (dst src : Reg) (e base : ℕ) (allowed : e ∈ literals)
    (apart : dst.val ≠ 213) (inReg : m src.val = base) (zero : m 12 = 0) (room : 256 < w.hi)
    (width : ∀ i ≤ e, (base^i).size ≤ (w.env 0).width) :
    ∃ z k, Steps w (Machine.literalPower dst src e) m z k ∧ k ≤ 14 ∧
      SameOutside ({dst.val,213} : Finset ℕ) m z ∧ z dst.val = (base^e : ℕ) := by
  obtain ⟨text,ok,value,fee⟩ := schedule dst src e allowed
  let head : Ops := [Machine.mov 213 src,.const dst 1]
  let u := evalBlock head m
  have pos : 1 ≤ e := by simp [literals] at allowed; omega
  have bw : addressBits base ≤ (w.env 0).width := by change base.size ≤ _; simpa using width 1 pos
  have one : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have safe : safeBlock w head m := by
    simp [head,Machine.mov,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
      inReg,zero,(src.isLt.trans room),dst.isLt.trans room,bw,one,show bits (0:ℤ)=0 from rfl]; omega
  have preF : SameOutside ({dst.val,213}:Finset ℕ) m u := evalBlock_frame (ops := head)
    (by simp [head,Machine.mov,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have init : u dst.val = (base^0 : ℕ) ∧ u 213 = (base^1 : ℕ) := by
    simp [u,head,Machine.mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,inReg,zero,Ne.symm apart]
  let xs := actions e.bits
  obtain ⟨tail,fr,last⟩ := squares w dst apart base e width room xs 0 1 u ok init.1 init.2
  have len (qs : List Action) : (instructions dst qs).length = qs.length := by
    induction qs with | nil => rfl | cons q qs ih => cases q <;> simp [instructions,ih]
  rw [text]
  have run := Steps.block (head++instructions dst xs) (Signed.safe_append safe tail)
  rw [Signed.eval_append] at run
  exact ⟨_,_,run,by simp [head,xs,len]; omega,preF.trans (evalBlock_frame fr),value ▸ last⟩

theorem dynamic {w : Window} {m : Memory} (dst base exp : Reg) (v e : ℕ)
    (apart : dst.val ≠ 212 ∧ dst.val ≠ 12 ∧ dst.val ≠ 13 ∧ dst ≠ exp ∧ dst ≠ base)
    (inputs : base.val ≠ 212 ∧ exp.val ≠ 212) (bv : m base.val = v) (ev : m exp.val = e)
    (zero : m 12 = 0) (one : m 13 = 1) (room : 256 < w.hi) (eb : e ≤ w.hi)
    (width : ∀ i ≤ e, (v^i).size ≤ (w.env 0).width) (baseWidth : v.size ≤ (w.env 0).width) :
    ∃ z, Steps w (Machine.power dst base exp) m z (5*e+5) ∧
      SameOutside ({dst.val,212,ctl}:Finset ℕ) m z ∧ z dst.val = (v^e : ℕ) := by
  let body : Text := .atom (.mul dst dst base)
  let d : Finset ℕ := {dst.val,212,ctl}
  have dr := dst.isLt.trans room
  have br := base.isLt.trans room
  have er := exp.isLt.trans room
  have ds := apart.1
  have d0 := apart.2.1
  have d1 := apart.2.2.1
  have de : exp.val ≠ dst.val := fun h => apart.2.2.2.1 (Fin.ext h.symm)
  have db : base.val ≠ dst.val := fun h => apart.2.2.2.2 (Fin.ext h.symm)
  have wo : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have vb : addressBits v ≤ _ := baseWidth
  have go (k : ℕ) : ∀ j, j+k=e → ∀ m : Memory, m 212 = k → m dst.val = (v^j : ℕ) →
      m base.val = v → m 13 = 1 → ∃ z, Steps w (Machine.countdown 212 body) m z (5*k+3) ∧
        SameOutside d m z ∧ z dst.val = (v^e : ℕ) := by
    induction k with
    | zero =>
      intro j sum m kx dx _ _
      have exit := Steps.whileDone (r := (212 : Reg)) (m := m) (body := .seq body (.atom (.sub 212 212 13)))
        (by change ¬0 < m 212; omega) room (by change bits (m 212) ≤ _; rw [kx]; exact Nat.zero_le _)
      refine ⟨_,by simpa [Machine.countdown,Machine.Reg.one] using exit,(SameOutside.refl d m).update (by simp [d]) 1,?_⟩
      simpa [show ctl = 256 from rfl,Finsupp.update_apply,ne_of_lt dst.isLt,show j=e by omega] using dx
    | succ k ih =>
      intro j sum m kx dx vreg unit
      let t := m.update dst.val (↑(v^(j+1)) : ℤ)
      have aw : addressBits (v^j) ≤ _ := width _ (by omega)
      have aw' : bits ((v:ℤ)^j) ≤ (w.env 0).width := by rw [← Nat.cast_pow]; exact aw
      have step := Steps.atom (w := w) (m := m) (.mul dst dst base) (by simp [Named.Op.lower]) (by
        simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,dx,vreg,aw',vb,br,dr])
      have mul : Steps w body m t 1 := by simpa [body,t,Named.Op.lower,bank,Op.eval,dx,vreg,pow_succ] using step
      have rem : t 212 = (k+1 : ℕ) := by simp [t,Finsupp.update_apply,Ne.symm ds,kx]
      have unit' : t 13 = 1 := by simp [t,Finsupp.update_apply,Ne.symm d1,unit]
      have word : bits ((k:ℤ)+1) ≤ (w.env 0).width := by
        simpa only [Nat.cast_add,Nat.cast_one] using Rank.address_word w (show k+1 ≤ w.hi by omega)
      have dec := Steps.atom (w := w) (m := t) (.sub (212:Reg) 212 13) (by simp [Named.Op.lower]) (by
        simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,rem,unit',word,wo]; omega)
      have sub : Steps w (.atom (.sub 212 212 13)) t (t.update 212 k) 1 := by
        simpa [Named.Op.lower,bank,Op.eval,rem,unit'] using dec
      let u := (t.update 212 (k:ℤ)).update ctl 1
      have fixed : SameOutside d m u := (((SameOutside.refl d m).update (by simp [d]) _).update (by simp [d]) _).update (by simp [d]) 1
      have regs : u 212 = k ∧ u dst.val = (v^(j+1) : ℕ) := by
        simp [u,t,Finsupp.update_apply,show ctl = 256 from rfl,ds,ne_of_lt dst.isLt]
      obtain ⟨z,rest,fr,out⟩ := ih (j+1) (by omega) u regs.1 regs.2
        ((fixed _ (by simp [d,db,inputs.1,show ctl = 256 from rfl,ne_of_lt base.isLt])).trans vreg)
        ((fixed _ (by simp [d,show ctl = 256 from rfl,Ne.symm d1])).trans unit)
      have run := Steps.whileMore (r := (212 : Reg)) (m := m) (by change 0 < m 212; omega) room
        (by change bits (m 212) ≤ _; simpa [kx] using word) (mul.seq sub) rest
      have charge : 5*(k+1)+3 = 1+(1+1)+2+(5*k+3) := by omega
      exact ⟨_,by rw [charge]; exact run,fixed.trans fr,out⟩
  let ops : Ops := [.const dst 1,Machine.mov 212 exp]
  let u := evalBlock ops m
  have ew : addressBits e ≤ (w.env 0).width := Rank.address_word w eb
  have safe : safeBlock w ops m := by
    simp [ops,Machine.mov,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,memoryAddresses,
      Finsupp.update_apply,ev,zero,de,Ne.symm d0,dr,er,wo,ew,show bits (0:ℤ)=0 from rfl]; omega
  have keep : SameOutside d m u := evalBlock_frame (ops := ops)
    (by simp [ops,d,Machine.mov,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have words : u 212 = e ∧ u dst.val = (v^0 : ℕ) := by
    simp [u,ops,Machine.mov,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ev,zero,de,Ne.symm d0,ds]
  obtain ⟨z,run,fr,out⟩ := go e 0 (by omega) u words.1 words.2
    ((keep _ (by simp [d,db,inputs.1,show ctl = 256 from rfl,ne_of_lt base.isLt])).trans bv)
    ((keep _ (by simp [d,show ctl = 256 from rfl,Ne.symm d1])).trans one)
  have cost : 5*e+5 = ops.length+(5*e+3) := by change _ = 2+(5*e+3); omega
  exact ⟨_,by rw [cost]; exact (Steps.block _ safe).seq run,keep.trans fr,out⟩

end LinftySVP.Layered.Main.Impl.Merge.Powers
