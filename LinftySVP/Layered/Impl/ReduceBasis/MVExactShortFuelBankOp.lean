import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunBank
import LinftySVP.Algorithm.ReturningHorizonBounds

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel ConditionBank ReturningHorizonBounds

def renameInstruction : Instr → Instr
  | .const d v => .const (number d) v
  | .add d a b => .add (number d) (number a) (number b)
  | .sub d a b => .sub (number d) (number a) (number b)
  | .mul d a b => .mul (number d) (number a) (number b)
  | .ediv d a b => .ediv (number d) (number a) (number b)
  | .emod d a b => .emod (number d) (number a) (number b)
  | .load d p => .load (number d) (number p)
  | .store p a => .store (number p) (number a)
  | .randBit d => .randBit (number d)
  | .jmpPos r target => .jmpPos (number r) target
  | .halt => .halt

theorem renameSize (t : Text) : (lowered (code t)).size=(lowered t).size := by
  induction t <;> simp_all [code,Named.Stmt.rename,lowered,Named.Stmt.lower,Stmt.size]

theorem renameFragment (t : Text) (p : ℕ) :
    fragment ctl (lowered (code t)) p=(fragment ctl (lowered t) p).map renameInstruction := by
  have size (a : Text) : (a.rename slot |>.lower bank 0).size=(a.lower bank 0).size := renameSize a
  have addr (r : R) : bank.address 0 (slot r)=number (bank.address 0 r) := by simp [bank,slot]
  induction t generalizing p with
  | skip => rfl
  | atom o =>
    cases o <;> simp [code,Named.Stmt.rename,Named.Op.rename,lowered,Named.Stmt.lower,
      Named.Op.lower,bank,slot,fragment,locations,Event.instruction,Op.instruction,renameInstruction]
  | seq a b ia ib =>
    simp only [code,Named.Stmt.rename,lowered,Named.Stmt.lower,fragment_seq,List.map_append] at *
    rw [ia,ib,size]
  | ifPos r a b ia ib =>
    simp only [code,Named.Stmt.rename,lowered,Named.Stmt.lower,fragment_ifPos,List.map_append,
      List.map_cons,List.map_nil] at *
    simp only [ia,ib,size,renameInstruction,addr,show number ctl=ctl from rfl]
  | whilePos r a ih =>
    simp only [code,Named.Stmt.rename,lowered,Named.Stmt.lower,fragment_whilePos,List.map_append,
      List.map_cons,List.map_nil] at *
    simp only [ih,size,renameInstruction,addr,show number ctl=ctl from rfl]

/-- Checks on the original instruction additional to the WordRAM prefix bounds. -/
def extraAccess (E : Finset ℕ) (X : ℕ) (u : Memory) : Instr → Prop
  | .load d p => number (u p).toNat=(u p).toNat ∧ number d∈E ∧ bits (u (u p).toNat)≤X
  | .store p a => number (u p).toNat=(u p).toNat ∧ (u p).toNat∈E ∧ bits (u a)≤X
  | .const d _ | .add d _ _ | .sub d _ _ | .mul d _ _ | .ediv d _ _ | .emod d _ _ => number d∈E
  | .jmpPos r _ => bits (u r)≤X
  | .randBit _ | .halt => False

theorem belowNumber {n T : ℕ} (hi : 256<T) (h : n<T) : number n<T := by
  by_cases large : 24<n
  · rwa [ConditionBank.high large]
  have bound : number n<256 := (slot (⟨n,by omega⟩ : R)).isLt
  omega

theorem renamedEffect {E X u n} (i : Instr) (base pc : ℕ) (al : Aligned u n) (ok : extraAccess E X u i) :
    let o := relocate base (renameInstruction i)
    (o.exec (base+pc) n).1=base+(i.exec pc u).1 ∧
    Aligned (i.exec pc u).2 (o.exec (base+pc) n).2 ∧
    SameOutside E n (o.exec (base+pc) n).2 := by
  have frame (a : ℕ) (v : ℤ) (inside : a∈E) : SameOutside E n (n.update a v) :=
    (SameOutside.refl E n).update inside v
  cases i <;> simp only [extraAccess] at ok
  all_goals try contradiction
  all_goals simp only [renameInstruction,relocate,FasterSVP.RAM.Instr.exec,al _,Nat.add_assoc]
  case load d p =>
    have read := al (u p).toNat
    rw [ok.1] at read
    rw [read]
    exact ⟨trivial,al.write _ _,frame _ _ ok.2.1⟩
  case store p a =>
    refine ⟨trivial,?_,frame _ _ ok.2.1⟩
    simpa only [ok.1] using al.write (u p).toNat (u a)
  case jmpPos r dst => split <;> exact ⟨rfl,al,SameOutside.refl E n⟩
  all_goals exact ⟨trivial,al.write _ _,frame _ _ ok⟩

theorem renamedSafe {E T X u n} (i : Instr) (base : ℕ) (hi : 256<T) (al : Aligned u n)
    (ok : extraAccess E X u i) (bd : WordRAM.Compiler.InstructionBounds T X u i) :
    let o := relocate base (renameInstruction i)
    (∀ a∈memoryAddresses n o, a<T) ∧ ∀ z∈operands n o, bits z≤X := by
  cases i <;> simp only [extraAccess] at ok
  all_goals try contradiction
  all_goals simp only [WordRAM.Compiler.InstructionBounds] at bd
  all_goals simp [renameInstruction,relocate,memoryAddresses,operands,al _]
  case load d p =>
    have rd := al (u p).toNat
    rw [ok.1] at rd
    rw [rd]
    exact ⟨⟨belowNumber hi bd.1,belowNumber hi bd.2.1,bd.2.2.1⟩,bd.2.2.2,ok.2.2⟩
  all_goals (repeat' apply And.intro) <;> first | apply belowNumber hi <;> tauto | tauto

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
