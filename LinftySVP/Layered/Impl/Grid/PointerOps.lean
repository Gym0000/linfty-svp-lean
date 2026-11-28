import LinftySVP.Layered.Impl.Grid.PointerTypes

namespace LinftySVP.Layered.Main.Impl.Grid.PointerTypes
open Algorithm Structured ReturningHorizonBounds

def Bin.instr : Bin → ℕ → ℕ → ℕ → Instr
  | .add => .add | .sub => .sub | .mul => .mul | .div => .ediv | .mod => .emod

def binOK (op : Bin) (d a b : ℕ) (g : Env) :=
  decide (d < 257 ∧ a < 257 ∧ b < 257) && (op.result (get g a) (get g b)).isSome

def binEnv (op : Bin) (d a b : ℕ) (g : Env) := (d,(op.result (get g a) (get g b)).getD .unknown)::g

def allowed (g : Env) : Instr → Bool
  | .const d _ => decide (d < 257)
  | .add d a b => binOK .add d a b g | .sub d a b => binOK .sub d a b g
  | .mul d a b => binOK .mul d a b g | .ediv d a b => binOK .div d a b g | .emod d a b => binOK .mod d a b g
  | .load d p => decide (d < 257 ∧ p < 257 ∧ get g p = .pointer)
  | .store p x => decide (p < 257 ∧ x < 257) && (get g p == .pointer) && (get g x).number
  | .jmpPos r _ => decide (r < 257 ∧ get g r ≠ .unknown)
  | .randBit _ | .halt => false

def outEnv (g : Env) : Instr → Env
  | .const d z => (d,lit z)::g
  | .add d a b => binEnv .add d a b g | .sub d a b => binEnv .sub d a b g
  | .mul d a b => binEnv .mul d a b g | .ediv d a b => binEnv .div d a b g | .emod d a b => binEnv .mod d a b g
  | .load d _ => (d,.word)::g
  | _ => g

def targets (g : Env) (pc : ℕ) : Instr → List ℕ
  | .jmpPos r dst =>
    match get g r with
    | .pointer | .positive => [dst]
    | .zero => [pc+1]
    | _ => [pc+1,dst]
  | _ => [pc+1]

def overhead (delta base : ℕ) := 2*(delta.size+base.size+2)

structure PairStep (g : Env) (i : Instr) (d b pc : ℕ) (lo hi : Memory) : Prop where
  destination : ((relocate b i).exec (b+pc) hi).1 = b+(i.exec pc lo).1
  memory : Rep d (outEnv g i) (i.exec pc lo).2 ((relocate b i).exec (b+pc) hi).2
  cost : instructionCost hi (relocate b i) ≤ instructionCost lo i+overhead d b
  target : (i.exec pc lo).1 ∈ targets g pc i

private theorem bin_known {op a b k} (h : Bin.result op a b = some k) : a ≠ .unknown ∧ b ≠ .unknown := by
  constructor
  · intro e; subst a; cases b <;> simp [Bin.result,Kind.nonnegative,Kind.number] at h
  · intro e; subst b; cases a <;> simp [Bin.result,Kind.nonnegative,Kind.number] at h

private theorem bin_numeric {op a b k} (h : Bin.result op a b = some k) (na : op ≠ .add) :
    a.number=true ∧ b.number=true := by
  simp only [Bin.result,beq_iff_eq,decide_eq_true_eq] at h
  by_contra hn
  simp_all [Bin.result,na]

private theorem bin_step (op : Bin) (g : Env) (d a b delta base pc : ℕ) (lo hi : Memory)
    (rep : Rep delta g lo hi) (ok : binOK op d a b g=true) : PairStep g (op.instr d a b) delta base pc lo hi := by
  simp only [binOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨dd,aa,bb⟩,out⟩ := ok
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp out
  have lx := rep.reg a aa
  have ly := rep.reg b bb
  obtain ⟨ka,kb⟩ := bin_known hk
  have wx := Kind.bits_le ka lx
  have wy := Kind.bits_le kb ly
  have mem := rep.write dd (Bin.correct hk lx ly)
  have cost : instructionCost hi (op.instr d a b) ≤ instructionCost lo (op.instr d a b)+overhead delta base := by
    by_cases e : op=.add
    · subst op; change 1+_+_+_+bits (hi a)+bits (hi b) ≤ 1+_+_+_+bits (lo a)+bits (lo b)+overhead delta base
      unfold overhead; omega
    · obtain ⟨ax,bx⟩ := bin_numeric hk e
      have y := Kind.same bx ly
      cases op <;> simp [Bin.instr,instructionCost,FasterSVP.RAM.Instr.cost,(Kind.same ax lx),y]
  cases op <;> refine ⟨by simp [Bin.instr,relocate,FasterSVP.RAM.Instr.exec,Nat.add_assoc],?_,cost,by simp [Bin.instr,targets,FasterSVP.RAM.Instr.exec]⟩
  all_goals simpa only [Bin.instr,relocate,FasterSVP.RAM.Instr.exec,outEnv,binEnv,hk,Option.getD_some,Bin.eval] using mem

private theorem address {g : Env} {delta : ℕ} {lo hi : Memory} {p : ℕ}
    (rep : Rep delta g lo hi) (hp : p<257) (kind : get g p=.pointer) :
    257 ≤ (lo p).toNat ∧ (hi p).toNat=(lo p).toNat+delta ∧
    hi (hi p).toNat=lo (lo p).toNat ∧ bits (hi p) ≤ bits (lo p)+delta.size+1 := by
  have h := rep.reg p hp
  rw [kind] at h
  obtain ⟨eq,low⟩ := h
  have big : 257 ≤ (lo p).toNat := by omega
  have addr : (hi p).toNat=(lo p).toNat+delta := by omega
  exact ⟨big,addr,addr ▸ rep.heap _ big,Kind.bits_le (a := .pointer) (by decide) ⟨eq,low⟩⟩

theorem step (g : Env) (i : Instr) (d b pc : ℕ) (lo hi : Memory) (rep : Rep d g lo hi)
    (ok : allowed g i=true) : PairStep g i d b pc lo hi := by
  cases i with
  | add x y z => exact bin_step .add g x y z d b pc lo hi rep ok
  | sub x y z => exact bin_step .sub g x y z d b pc lo hi rep ok
  | mul x y z => exact bin_step .mul g x y z d b pc lo hi rep ok
  | ediv x y z => exact bin_step .div g x y z d b pc lo hi rep ok
  | emod x y z => exact bin_step .mod g x y z d b pc lo hi rep ok
  | const dst z =>
    have small : dst < 257 := of_decide_eq_true ok
    exact ⟨Nat.add_assoc ..,rep.write small (lit_rel z d),Nat.le_add_right ..,by simp [targets,FasterSVP.RAM.Instr.exec]⟩
  | load dst p =>
    obtain ⟨small,pp,kind⟩ : dst < 257 ∧ p < 257 ∧ get g p=.pointer := of_decide_eq_true ok
    obtain ⟨_,_,same,ww⟩ := address rep pp kind
    refine ⟨Nat.add_assoc ..,rep.write small (show Kind.word.Rel d _ _ from same),?_,by simp [targets,FasterSVP.RAM.Instr.exec]⟩
    change 1+_+_+bits (hi p)+bits (hi (hi p).toNat) ≤ 1+_+_+bits (lo p)+bits (lo (lo p).toNat)+overhead d b
    rw [same]; unfold overhead; omega
  | store p r =>
    simp only [allowed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨⟨pp,rr⟩,kind⟩,numeric⟩ := ok
    obtain ⟨high,offset,_,ww⟩ := address rep pp kind
    have same := Kind.same numeric (rep.reg r rr)
    refine ⟨Nat.add_assoc ..,?_,?_,by simp [targets,FasterSVP.RAM.Instr.exec]⟩
    · change Rep d g (lo.update (lo p).toNat (lo r)) (hi.update (hi p).toNat (hi r))
      rw [offset,same]; exact rep.store high
    · change 1+_+_+bits (hi p)+bits (hi r) ≤ 1+_+_+bits (lo p)+bits (lo r)+overhead d b
      rw [same]; unfold overhead; omega
  | jmpPos r target =>
    obtain ⟨rr,known⟩ : r<257 ∧ get g r≠.unknown := of_decide_eq_true ok
    have m := rep.reg r rr
    have sign := Kind.sign known m
    have wx := Kind.bits_le known m
    have dest := Implementation.MatrixParsing.addressBits_add_le b target
    refine ⟨?_,rep,?_,?_⟩
    · by_cases on : 0<lo r <;> simp [relocate,FasterSVP.RAM.Instr.exec,on,sign,Nat.add_assoc]
    · change 1+addressBits r+addressBits (b+target)+bits (hi r) ≤ 1+addressBits r+addressBits target+bits (lo r)+overhead d b
      have sameSize : addressBits b=b.size := rfl
      unfold overhead; omega
    · by_cases pos : 0 < lo r <;> cases hk : get g r <;> simp_all [targets,Kind.Rel,FasterSVP.RAM.Instr.exec] <;> omega
  | randBit r => cases ok
  | halt => cases ok

end LinftySVP.Layered.Main.Impl.Grid.PointerTypes
