import LinftySVP.Layered.Alloc
import LinftySVP.Layered.Lib.Regs

/-! Sequential rules for named blocks and allocation instructions. -/

noncomputable section
namespace LinftySVP.Layered
open Algorithm Structured Constructors.Resources

def Next.toBlock {V : Type} {bank : Named.Allocation V} {base : ℕ} {a : Stmt} {entry : Memory → Prop}
    (c : Returning (bank.limit base) a entry) (ops : List (Named.Op V)) :
    Next c (blockCert bank base ops).val :=
  ⟨fun _ => ops.length, fun _ _ _ _ => trivial, fun _ _ z _ => (blockCert bank base ops).property z.2⟩

theorem block_cons_add {V : Type} {bank : Named.Allocation V} {base L : ℕ} {e : Envelope}
    {op : Named.Op V} {rest : List (Named.Op V)} {P M Q : HProp} {U T : ℕ}
    (head : Triple (Returning.atom (bank.limit base) (op.lower bank base)) P M U L e)
    (tail : Triple (blockCert bank base rest).val M Q T L e) :
    Triple (blockCert bank base (op :: rest)).val P Q (U + T) L e :=
  Triple.seq (Next.toBlock _ rest) head tail

theorem block_cons {V : Type} {bank : Named.Allocation V} {base L : ℕ} {e : Envelope}
    {op : Named.Op V} {rest : List (Named.Op V)} {P M Q : HProp} {U : ℕ}
    (head : Triple (Returning.atom (bank.limit base) (op.lower bank base)) P M U L e)
    (tail : Triple (blockCert bank base rest).val M Q (U * rest.length) L e) :
    Triple (blockCert bank base (op :: rest)).val P Q (U * (op :: rest).length) L e := by
  have cost : U + U * rest.length = U * (op :: rest).length := by
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
  exact cost ▸ block_cons_add head tail

theorem block_nil {V : Type} {bank : Named.Allocation V} {base L unitCost : ℕ} {P Q : HProp} {e : Envelope}
    (hq : P ⊢ₕ Q) : Triple (blockCert bank base []).val P Q (unitCost * 0) L e :=
  (Triple.skip _ _ P e).consequence (fun _ h => h) hq (Nat.zero_le _)

theorem triple_pre {ctl L T : ℕ} {code : Stmt} {entry : Memory → Prop}
    {c : Returning ctl code entry} {P Q : HProp} {e : Envelope}
    (specialize : ∀ h, P h → ∃ P' : HProp, P' h ∧ Triple c P' Q T L e) :
    Triple c P Q T L e := by
  have framed (s : State) (F : HProp) (hs : holds (P ∗ F) s.mem) :
      ∃ P', holds (P' ∗ F) s.mem ∧ Triple c P' Q T L e := by
    obtain ⟨d,l,f,hl,hf,hd,he⟩ := hs
    obtain ⟨P',hp,contract⟩ := specialize l hl
    exact ⟨P',⟨d,l,f,hp,hf,hd,he⟩,contract⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro m ⟨d,hd⟩
    obtain ⟨P',hp,contract⟩ := specialize _ hd
    exact contract.valid m ⟨d,hp⟩
  · intro s F hs
    obtain ⟨_,hp,contract⟩ := framed s F hs
    exact contract.post s F hp
  · intro s F hs
    obtain ⟨_,hp,contract⟩ := framed s F hs
    exact contract.time s F hp
  · intro prog s F hs
    obtain ⟨_,hp,contract⟩ := framed s F hs
    exact contract.prefix prog s F hp

theorem price_mono {A B W X : ℕ} (addr : A ≤ B) (width : W ≤ X) :
    price A W ≤ price B X := by
  unfold price
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 addr) 1)
    (Nat.pow_le_pow_left (Nat.add_le_add_right width 1) 2)

theorem sep_pure (P : HProp) (φ : Prop) : P ∗ ⌜φ⌝ = fun h => φ ∧ P h := by
  funext h
  apply propext
  constructor
  · rintro ⟨l,r,hl,⟨hp,hr⟩,_,rfl⟩
    change r = (fun _ => none) at hr
    subst r
    exact ⟨hp,by simpa using hl⟩
  · rintro ⟨hp,hs⟩
    exact ⟨h,fun _ => none,hs,⟨hp,rfl⟩,fun _ => Or.inr rfl,by simp⟩

theorem pool_parts (b lo hi : ℕ) :
    Pool b lo hi = fun h => lo ≤ hi ∧ ((b ↦ₕ (lo : ℤ)) ∗ Junk lo (hi-lo)) h := by
  rw [Pool,← sep_assoc,sep_pure]

namespace Alloc

end Alloc

/-- Symbolic register values together with the caller's description of the owned data. -/
structure BlockState (V D : Type) where
  regs : V → ℤ
  data : D

def BlockState.setReg {V D : Type} [DecidableEq V] (i : BlockState V D) (r : V) (z : ℤ) :
    BlockState V D := { i with regs := Function.update i.regs r z }

/-- Data representation and frame-preserving access at the named read and write ports. -/
structure BlockMemory (D Read Write : Type) where
  owns : D → HProp
  readAddr : Read → ℕ
  writeAddr : Write → ℕ
  read : D → Read → ℤ
  write : D → Write → ℤ → D
  read_spec : ∀ i p m, holds (owns i) m → m (readAddr p) = read i p
  write_spec : ∀ i p z m F, holds (owns i ∗ F) m → holds (owns (write i p z) ∗ F) (m.update (writeAddr p) z)

inductive BlockAction (V Read Write : Type)
  | lit (dst : V) (value : ℤ)
  | arith (op : Refines.Arithmetic) (dst lhs rhs : V)
  | load (dst ptr : V) (port : Read)
  | store (ptr src : V) (port : Write)

namespace BlockAction
variable {V D R W : Type}

def named : BlockAction V R W → Named.Op V
  | .lit d v => .const d v
  | .arith .add d a b => .add d a b
  | .arith .sub d a b => .sub d a b
  | .arith .mul d a b => .mul d a b
  | .arith .ediv d a b => .ediv d a b
  | .arith .emod d a b => .emod d a b
  | .load d ptr _ => .load d ptr
  | .store ptr src _ => .store ptr src

def update [DecidableEq V] (mem : BlockMemory D R W) (i : BlockState V D) :
    BlockAction V R W → BlockState V D
  | .lit d v => i.setReg d v
  | .arith op d a b => i.setReg d (op.eval (i.regs a) (i.regs b))
  | .load d _ p => i.setReg d (mem.read i.data p)
  | .store _ src p => { i with data := mem.write i.data p (i.regs src) }

def safe (mem : BlockMemory D R W) (e : Envelope) (i : BlockState V D) : BlockAction V R W → Prop
  | .lit _ v => bits v ≤ e.width
  | .arith _ _ a b => bits (i.regs a) ≤ e.width ∧ bits (i.regs b) ≤ e.width
  | .load _ ptr p => i.regs ptr = (mem.readAddr p : ℤ) ∧ mem.readAddr p < e.cells ∧
      bits (mem.readAddr p : ℤ) ≤ e.width ∧ bits (mem.read i.data p) ≤ e.width
  | .store ptr src p => i.regs ptr = (mem.writeAddr p : ℤ) ∧ mem.writeAddr p < e.cells ∧
      bits (mem.writeAddr p : ℤ) ≤ e.width ∧ bits (i.regs src) ≤ e.width

def owned (bank : Named.Allocation V) (base : ℕ) (mem : BlockMemory D R W) (i : BlockState V D) :
    HProp := Regs bank base i.regs ∗ mem.owns i.data

theorem spec [DecidableEq V] (bank : Named.Allocation V) (base A L : ℕ) (mem : BlockMemory D R W)
    (e : Envelope) (cells : bank.limit base ≤ e.cells) (addr : e.cells ≤ 2^A)
    (i : BlockState V D) (op : BlockAction V R W) (ok : op.safe mem e i) :
    Triple (Returning.atom (bank.limit base) (op.named.lower bank base)) (owned bank base mem i)
      (owned bank base mem (op.update mem i)) (price A e.width) L e := by
  cases op with
  | lit d v =>
    exact (const_reg bank base A L ∅ i.regs d v e (by simp) cells addr ok).frame _
  | arith op d a b =>
    have contract := (Triple.arith (e := e) (L := L) bank base ∅ i.regs op d a b A
      (by simp) cells addr ok.1 ok.2).frame (mem.owns i.data)
    cases op <;> exact contract
  | load d ptr p =>
    exact load_reg_at bank base A L ∅ i.regs d ptr (mem.readAddr p) (mem.read i.data p) e
      (by simp) (by simp) ok.1 cells ok.2.1 addr ok.2.2.1
      (fun m h => ⟨mem.read_spec i.data p m h, ok.2.2.2⟩)
  | store ptr src p =>
    exact store_reg_at bank base A L ∅ i.regs ptr src (mem.writeAddr p) e
      (by simp) (by simp) ok.1 cells ok.2.1 addr ok.2.2.1 ok.2.2.2
      (mem.write_spec i.data p (i.regs src))

def checked [DecidableEq V] (mem : BlockMemory D R W) (e : Envelope) (j : BlockState V D) :
    List (BlockAction V R W) → BlockState V D → Prop
  | [], i => (∀ r, i.regs r = j.regs r) ∧ i.data = j.data
  | op :: ops, i => op.safe mem e i ∧ checked mem e j ops (op.update mem i)

/-- Execute the fixed named block with a checked symbolic state at every instruction. -/
theorem block_spec [DecidableEq V] (bank : Named.Allocation V) (base A L : ℕ) (mem : BlockMemory D R W)
    (e : Envelope) (cells : bank.limit base ≤ e.cells) (addr : e.cells ≤ 2^A)
    (ops : List (BlockAction V R W)) {i j : BlockState V D} (ok : checked mem e j ops i) :
    Triple (blockCert bank base (ops.map named)).val (owned bank base mem i) (owned bank base mem j)
      (price A e.width * ops.length) L e := by
  induction ops generalizing i with
  | nil =>
    obtain ⟨i, v⟩ := i
    obtain ⟨j, w⟩ := j
    have eqn := congrArg₂ (BlockState.mk (V := V) (D := D)) (funext ok.1) ok.2
    exact block_nil (by rw [eqn]; exact entails_refl)
  | cons op ops ih =>
    change Triple (blockCert bank base (op.named :: ops.map named)).val
      (owned bank base mem i) (owned bank base mem j) (price A e.width * (ops.length+1)) L e
    simpa only [List.length_cons, List.length_map] using
      block_cons (rest := ops.map named) (op := op.named) (Q := owned bank base mem j)
        (spec bank base A L mem e cells addr i op ok.1)
        (by simpa only [List.length_map] using ih ok.2)
end BlockAction

theorem int_one_ediv_succ (n : ℕ) :
    (1 : ℤ)/((n : ℤ)+1) = if n = 0 then 1 else 0 := by
  split
  · subst n; decide
  · apply Int.ediv_eq_zero_of_lt <;> omega

/-- An integer flag for a natural-number comparison using division. -/
theorem int_one_ediv_quot_succ (v m : ℕ) (hm : 0 < m) :
    (1 : ℤ)/((v : ℤ)/(m : ℤ)+1) = if v < m then 1 else 0 := by
  change 1/((↑(v/m) : ℤ)+1) = _
  rw [int_one_ediv_succ]
  simp only [Nat.div_eq_zero_iff_lt hm]

end LinftySVP.Layered
