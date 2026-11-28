import LinftySVP.Layered.Prefix

/-! Framed functional postconditions hold at all placements. Time and operand
prefixes apply at placements below the caller's code limit. -/

noncomputable section
namespace LinftySVP.Layered
open Algorithm Structured Constructors Resources ResourceRulesReturning

abbrev FramedPost {ctl : ℕ} {a : Stmt} {p : Memory → Prop}
    (c : Returning ctl a p) (P Q : HProp) : Prop :=
  ∀ s F, holds (P ∗ F) s.mem → ∀ z ∈ (c.law s).support, holds (Q ∗ F) z.2.mem

structure Triple {ctl : ℕ} {code : Stmt} {entry : Memory → Prop}
    (c : Returning ctl code entry) (P Q : HProp) (T limit : ℕ) (env : Envelope) : Prop where
  valid : ∀ m, holds P m → entry m
  post : FramedPost c P Q
  time : ∀ s F, holds (P ∗ F) s.mem → s.halted = false → s.pc + code.size ≤ limit →
    ∀ z ∈ (c.law s).support, z.2.time ≤ s.time + T
  «prefix» : FragmentPrefix c P limit env

variable {ctl r L : ℕ} {a b : Stmt} {p q : Memory → Prop} {e : Envelope}
variable {ca : Returning ctl a p} {cb : Returning ctl b q}

theorem Triple.run {P Q : HProp} {T : ℕ} (h : Triple ca P Q T L e)
    (s : State) (F : HProp) (hs : holds (P ∗ F) s.mem) (hr : s.halted = false)
    (hl : s.pc+a.size ≤ L) (z) (hz : z ∈ (ca.law s).support) :
    holds (Q ∗ F) z.2.mem ∧ z.2.time ≤ s.time + T :=
  ⟨h.post s F hs z hz, h.time s F hs hr hl z hz⟩

def exactCells (d : Finset ℕ) (m : Memory) : HProp := fun h => h = Heap.slice d m
def atomCells (op : Op) (m : Memory) : Finset ℕ := (memoryAddresses m op.instruction).toFinset
theorem atom_owns_write (op : Op) (m : Memory) : op.writeAddress m ∈ atomCells op m := by
  cases op <;> simp [Op.writeAddress, atomCells, memoryAddresses, Op.instruction]

private theorem atom_bounds {e : Envelope} {op : Op} {m m' : Memory}
    (safe : WordRAM.Compiler.InstructionBounds e.cells e.width m op.instruction)
    (hm : holds (exactCells (atomCells op m) m) m') :
    WordRAM.Compiler.InstructionBounds e.cells e.width m' op.instruction := by
  obtain ⟨d,he⟩ := hm
  have agree (a) (ha : a ∈ memoryAddresses m op.instruction) : m' a = m a := by
    have owned : a ∈ atomCells op m := List.mem_toFinset.mpr ha
    have read := congrFun (show Heap.slice d m' = Heap.slice (atomCells op m) m from he) a
    by_cases hd : a ∈ d <;> simp_all [Heap.slice]
  cases op <;> simp [Op.instruction, memoryAddresses] at agree <;>
    simp_all [Op.instruction, WordRAM.Compiler.InstructionBounds]

theorem slice_value {d : Finset ℕ} {m : ℕ → ℤ} {a : ℕ} {v : ℤ}
    (h : Heap.slice d m a = some v) : m a = v := by
  by_cases ha : a ∈ d <;> simp_all [Heap.slice]

theorem holds_read {P : HProp} {m : Memory} {a : ℕ} {v : ℤ}
    (h : holds P m) (owns : ∀ l, P l → l a = some v) : m a = v :=
  slice_value (owns _ h.choose_spec)

theorem holds_right {P Q : HProp} {m : Memory} (h : holds (P ∗ Q) m) : holds Q m :=
  holds_left (by rwa [sep_comm] at h)

theorem point_value {m : Memory} {a : ℕ} {v : ℤ} (h : holds (a ↦ₕ v) m) : m a = v :=
  holds_read h fun l hl => by rw [show l = _ from hl]; simp [Heap.slice]

theorem update_slice {d : Finset ℕ} {a : ℕ} (ha : a ∈ d) (w : ℕ → ℤ) (v : ℤ) :
    Function.update (Heap.slice d w) a (some v) = Heap.slice d (Function.update w a v) := by
  funext i
  by_cases hi : i = a <;> simp [Heap.slice, hi, ha, Function.update_of_ne]

theorem update_point {a : ℕ} {old : ℤ} {l : Heap} (h : (a ↦ₕ old) l) (v : ℤ) :
    (a ↦ₕ v) (Function.update l a (some v)) := by
  rw [show l = _ from h]
  funext i
  by_cases hi : i = a <;> simp [Heap.slice, hi, Function.update_of_ne]

theorem holds_write {P Q F : HProp} {m : Memory} {a : ℕ} {v : ℤ}
    (hp : holds (P ∗ F) m)
    (write : ∀ l, P l → (∃ old, l a = some old) ∧ Q (Function.update l a (some v))) :
    holds (Q ∗ F) (m.update a v) := by
  obtain ⟨d,l,f,hl,hf,hd,he⟩ := hp
  obtain ⟨⟨old,hv⟩,out⟩ := write l hl
  have mem : a ∈ d := by
    by_contra hn
    simpa [Heap.slice,hn,hv] using congrFun he a
  refine ⟨d,Function.update l a (some v),f,out,hf,?_,?_⟩
  · intro i
    by_cases hi : i = a
    · subst i
      exact Or.inr ((hd a).resolve_left (by simp [hv]))
    · simpa [Function.update_of_ne hi] using hd i
  · funext i
    by_cases hi : i = a
    · subst i; simp [Heap.slice,mem]
    · simpa [Heap.slice,Function.update_of_ne hi,Finsupp.update_apply,hi] using congrFun he i

theorem write_point {F : HProp} {m : Memory} {a : ℕ} {old : ℤ}
    (hs : holds ((a ↦ₕ old) ∗ F) m) (v : ℤ) : holds ((a ↦ₕ v) ∗ F) (m.update a v) :=
  holds_write hs fun l hl => ⟨⟨old, by rw [show l = _ from hl]; simp [Heap.slice]⟩,update_point hl v⟩

theorem atom_rule {op : Op} {P Q : HProp} {T : ℕ}
    (safe : ∀ m, holds P m → WordRAM.Compiler.InstructionBounds e.cells e.width m op.instruction)
    (cost : ∀ m, holds P m → instructionCost m op.instruction ≤ T)
    (post : ∀ m F, holds (P ∗ F) m → ∀ b, holds (Q ∗ F) (op.eval m b)) :
    Triple (Returning.atom ctl op) P Q T L e := by
  refine ⟨fun _ _ => trivial, ?_, ?_, atom_prefix safe⟩
  · intro s F hs z hz
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have input := post s.mem F hs
    cases op <;> simp only [eventStep] at ht
    all_goals first
    | obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht; exact input b
    | obtain rfl := (PMF.mem_support_pure_iff _ _).mp ht; exact input false
  · intro s F hs _ _ z hz
    obtain ⟨t,ht,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact (eventStep_time _ _ _ ht).le.trans (Nat.add_le_add_left (cost _ (holds_left hs)) _)

private theorem exact_agree {m u : Memory} {op : Op} (hm : holds (exactCells (atomCells op m) m) u)
    (a : ℕ) (ha : a ∈ memoryAddresses m op.instruction) : u a = m a :=
  holds_read hm fun l hl => by rw [show l = _ from hl]; simp [Heap.slice,atomCells,ha]

theorem Triple.atom (ctl L : ℕ) (op : Op) (m : Memory) (e : Envelope)
    (safe : WordRAM.Compiler.InstructionBounds e.cells e.width m op.instruction)
    (reads : ∀ z ∈ operands m op.instruction, bits z ≤ e.width) :
    Triple (Returning.atom ctl op) (exactCells (atomCells op m) m)
      (hexists fun b : Bool => exactCells (atomCells op m) (op.eval m b))
      (instructionCost m op.instruction) L e := by
  apply atom_rule (fun _ hm => atom_bounds safe hm)
  · intro u hu
    have agree := exact_agree hu
    cases op <;> simp [Op.instruction,memoryAddresses] at agree <;>
      simp_all [Op.instruction,instructionCost,FasterSVP.RAM.Instr.cost]
  · intro u F hu b
    have agree := exact_agree (holds_left hu)
    let a := op.writeAddress m
    let v := op.eval m b a
    have eqn : op.eval u b = u.update a v := by
      cases op <;> simp [Op.instruction,memoryAddresses] at agree <;> simp_all [a,v,Op.writeAddress,Op.eval]
    rw [eqn]
    apply holds_write hu
    intro l hl
    rw [show l = _ from hl]
    have ha := atom_owns_write op m
    refine ⟨⟨m a, by simp [Heap.slice,a,ha]⟩, b, ?_⟩
    rw [update_slice ha]
    apply congrArg (Heap.slice _)
    funext i
    change Function.update (⇑m) a v i = _
    by_cases hi : i = a
    · subst i; exact Function.update_self ..
    · simpa [Function.update_of_ne hi] using (op.eval_preserves m b i hi).symm

theorem Triple.consequence {P Q P' Q' : HProp} {T T' : ℕ} (h : Triple ca P Q T L e)
    (hp : P' ⊢ₕ P) (hq : Q ⊢ₕ Q') (ht : T ≤ T') : Triple ca P' Q' T' L e := by
  have pre (F) := @holds_mono _ _ (sep_mono hp (fun _ x => x : F ⊢ₕ F))
  refine ⟨fun _ hm => h.valid _ (holds_mono hp hm), ?_, ?_, ?_⟩
  · intro s F hs z hz
    exact holds_mono (sep_mono hq (fun _ x => x)) (h.post s F (pre F hs) z hz)
  · intro s F hs hr hl z hz
    exact (h.time s F (pre F hs) hr hl z hz).trans (Nat.add_le_add_left ht _)
  · intro prog s F hs
    exact h.prefix prog s F (pre F hs)

theorem Triple.fairBit (ctl d L : ℕ) (v : ℤ) (hd : d < e.cells) :
    Triple (Returning.atom ctl (.fairBit d)) (d ↦ₕ v)
      (hexists fun b : Bool => d ↦ₕ (if b then 1 else 0)) (1 + addressBits d) L e := by
  apply atom_rule (op := .fairBit d) (e := e) (fun _ _ => hd) (fun _ _ => le_rfl)
  intro m F hs b
  exact holds_mono (sep_mono (fun _ hl => ⟨b,hl⟩) (fun _ hf => hf))
    (write_point hs (if b then 1 else 0))

theorem Triple.skip (ctl L : ℕ) (P : HProp) (e : Envelope) :
    Triple (Returning.skip ctl) P P 0 L e := by
  refine ⟨fun _ _ => trivial, ?_, ?_, ?_⟩
  · intro s F h z hz
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    exact h
  · intro s F h _ _ z hz
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    exact le_rfl
  · intro prog s _ _ _ _ _ cells width _ _ h next
    exact next (0,s) ((PMF.mem_support_pure_iff _ _).mpr rfl) (Nat.zero_le _)

theorem Triple.frame {P Q : HProp} {T : ℕ} (h : Triple ca P Q T L e) (R : HProp) :
    Triple ca (P ∗ R) (Q ∗ R) T L e := by
  refine ⟨fun _ hm => h.valid _ (holds_left hm), ?_, ?_, ?_⟩
  · intro s F hs z hz
    rw [sep_assoc] at hs ⊢
    exact h.post s (R ∗ F) hs z hz
  · intro s F hs
    exact h.time s (R ∗ F) (by rwa [← sep_assoc])
  · intro prog s F hs
    exact h.prefix prog s (R ∗ F) (by rwa [← sep_assoc])

structure Next (ca : Returning ctl a p) (cb : Returning ctl b q) where
  bound : State → ℕ
  valid : ∀ s, p s.mem → ∀ z ∈ (ca.law s).support, q z.2.mem
  bounded : ∀ s, p s.mem → ∀ z ∈ (ca.law s).support, cb.bound z.2 ≤ bound s

def Next.exec (h : Next ca cb) := ca.seq cb h.valid h.bound h.bounded

theorem Next.prefix_rule (h : Next ca cb) {P M : HProp}
    (valid : ∀ m, holds P m → p m)
    (post : ∀ s F, holds (P ∗ F) s.mem → ∀ z ∈ (ca.law s).support, holds (M ∗ F) z.2.mem)
    (ha : FragmentPrefix ca P L e) (hb : FragmentPrefix cb M L e) :
    FragmentPrefix h.exec P L e := by
  intro prog s F hs live placed place cells width hc hw
  change s.pc + (a.size+b.size) ≤ L at place
  apply Continues.bind (ha prog s F hs live placed.first (by omega) cells width hc hw)
  intro z hz
  have entry := valid _ (holds_left hs)
  have pc := ca.return_pc s entry z hz
  exact hb prog z.2 F (post s F hs z hz) (ca.running s entry live z hz)
    (by simpa only [pc] using placed.second) (by omega) cells width hc hw

theorem Triple.seq (h : Next ca cb) {P M Q : HProp} {U V : ℕ}
    (ha : Triple ca P M U L e) (hb : Triple cb M Q V L e) :
    Triple h.exec P Q (U+V) L e := by
  refine ⟨ha.valid, ?_, ?_, h.prefix_rule ha.valid ha.post ha.prefix hb.prefix⟩
  · intro s F hs z hz
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact hb.post x.2 F (ha.post s F hs x hx) y hy
  · intro s F hs live place z hz
    obtain ⟨x,hx,hz⟩ := (PMF.mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have initial := ha.valid _ (holds_left hs)
    have pc := ca.return_pc s initial x hx
    change s.pc + (a.size+b.size) ≤ L at place
    obtain ⟨mid,tc⟩ := ha.run s F hs live (by omega) x hx
    have td := hb.time x.2 F mid (ca.running s initial live x hx) (by omega) y hy
    dsimp only; omega

structure BranchPrice (P : HProp) (ctl r L A W : ℕ) (e : Envelope) : Prop where
  distinct : ctl ≠ r
  addresses : ∀ h, P h → max L (max ctl r) < 2^A
  one : 1 ≤ W
  test : ∀ h, P h → ∃ v, h r = some v ∧ bits v ≤ W
  cells : ∀ h, P h → max ctl r < e.cells
  literal : 1 ≤ e.width

theorem BranchPrice.test_time {P : HProp} {A W : ℕ} (h : BranchPrice P ctl r L A W e)
    {s : State} (hs : holds P s.mem) {target : ℕ} (ht : target ≤ L) :
    (testState r target s).time ≤ s.time + price A W := by
  obtain ⟨v,hv,hw⟩ := h.test _ hs.choose_spec
  have addr := h.addresses _ hs.choose_spec
  apply Nat.add_le_add_left (cost_le_price (i := .jmpPos r target) _) s.time
  simpa [FitsPrice,pricedAddresses,operands,slice_value hv] using
    (show (r < 2^A ∧ target < 2^A) ∧ bits v ≤ W from ⟨⟨by omega,by omega⟩,hw⟩)

theorem BranchPrice.transfer_time {P : HProp} {A W : ℕ} (h : BranchPrice P ctl r L A W e)
    {m : Memory} (hs : holds P m) (s : State) {target : ℕ} (ht : target ≤ L) :
    (transfer ctl target s).time ≤ s.time + 2*price A W := by
  have addr := h.addresses _ hs.choose_spec
  have one : bits (1 : ℤ) ≤ W := h.one
  have first := cost_le_price (m := s.mem) (i := .const ctl 1) (A := A) (W := W) (by
    simp [FitsPrice,pricedAddresses,memoryAddresses,operands,one]; omega)
  have second := cost_le_price (m := s.mem.update ctl 1) (i := .jmpPos ctl target) (A := A) (W := W)
    (by simp [FitsPrice,pricedAddresses,operands,one]; omega)
  change s.time + instructionCost s.mem (.const ctl 1) +
    instructionCost (s.mem.update ctl 1) (.jmpPos ctl target) ≤ _
  omega

namespace Refines
inductive Arithmetic where | add | sub | mul | ediv | emod
def Arithmetic.op (d a b : ℕ) : Arithmetic → Op
  | .add => .add d a b | .sub => .sub d a b | .mul => .mul d a b
  | .ediv => .ediv d a b | .emod => .emod d a b
def Arithmetic.eval (x y : ℤ) : Arithmetic → ℤ
  | .add => x+y | .sub => x-y | .mul => x*y | .ediv => x/y | .emod => x%y
end Refines

theorem Refines.Arithmetic.triple (op : Refines.Arithmetic) {d l r A W : ℕ} {P Q : HProp}
    {x y : ℤ} (addr : max d (max l r) < 2^A) (cells : max d (max l r) < e.cells)
    (width : W ≤ e.width)
    (read : ∀ m, holds P m → m l = x ∧ m r = y ∧ bits x ≤ W ∧ bits y ≤ W)
    (write : ∀ m F, holds (P ∗ F) m → holds (Q ∗ F) (m.update d (op.eval x y))) :
    Triple (Returning.atom ctl (op.op d l r)) P Q (price A W) L e := by
  apply atom_rule
  · intro m hm
    obtain ⟨hl,hr,wl,wr⟩ := read m hm
    cases op <;> simp [Arithmetic.op,Op.instruction,WordRAM.Compiler.InstructionBounds,hl,hr] <;> omega
  · intro m hm
    obtain ⟨hl,hr,wl,wr⟩ := read m hm
    apply cost_le_price
    cases op <;> simp [Arithmetic.op,Op.instruction,FitsPrice,pricedAddresses,memoryAddresses,operands,
      hl,hr,wl,wr] <;> omega
  · intro m F hs b
    obtain ⟨hl,hr,_,_⟩ := read m (holds_left hs)
    cases op <;> simpa [Arithmetic.op,Arithmetic.eval,Op.eval,hl,hr] using write m F hs

theorem Triple.arith {V : Type} [DecidableEq V] (bank : Named.Allocation V) (base : ℕ)
    (holes : Finset ℕ) (v : V → ℤ) (op : Refines.Arithmetic) (d l r : V) (A : ℕ)
    (owned : ∀ i ∈ [d,l,r], bank.address base i ∉ holes)
    (cells : bank.limit base ≤ e.cells) (addr : e.cells ≤ 2^A)
    (wl : bits (v l) ≤ e.width) (wr : bits (v r) ≤ e.width) :
    Triple (Returning.atom (bank.limit base) (op.op (bank.address base d) (bank.address base l)
      (bank.address base r))) (RegsExcept bank base holes v)
      (RegsExcept bank base holes (Function.update v d (op.eval (v l) (v r))))
      (price A e.width) L e := by
  have bound (i : V) := (bank.address_bounds base i).2
  have hd := owned d (by simp)
  apply op.triple (W := e.width) (by have := bound d; have := bound l; have := bound r; omega)
    (by have := bound d; have := bound l; have := bound r; omega) le_rfl
    (x := v l) (y := v r)
  · intro m hm
    exact ⟨holds_read hm (fun _ h => h.2 l (owned l (by simp))),
      holds_read hm (fun _ h => h.2 r (owned r (by simp))),wl,wr⟩
  · intro m F hs
    apply holds_write hs
    rintro h ⟨⟨w,hw⟩,reg⟩
    refine ⟨⟨_,reg d hd⟩,⟨_,by rw [hw]; apply update_slice; simp [hd,bank.address_mem]⟩,?_⟩
    intro i hi
    by_cases eqn : i = d
    · subst i; simp
    · simp [Function.update_of_ne eqn, Function.update_of_ne (((bank.address_eq_iff base i d).not.mpr eqn)),
        reg i hi]

theorem sep_left_comm (P Q R : HProp) : P ∗ Q ∗ R = Q ∗ P ∗ R := by
  rw [← sep_assoc,sep_comm P Q,sep_assoc]

theorem array_value {p i : ℕ} {xs : List ℤ} {h : Heap} (ha : IsArray p xs h)
    (hi : i < xs.length) : h (p+i) = some xs[i] := by
  rw [show h = _ from ha]
  simp [Heap.slice,cellRange,hi]

section Arrays
variable (ctl d ptr p i A L : ℕ) (xs : List ℤ) (old : ℤ) (e : Envelope)
    (hi : i < xs.length) (cells : max d (max ptr (p+i)) < e.cells) (addr : e.cells ≤ 2^A)
    (pointer : bits (p+i : ℕ) ≤ e.width)

end Arrays

/-- A list of named primitive instructions executes from left to right. -/
def block {V : Type} : List (Named.Op V) → Named.Stmt V
  | [] => .skip
  | op :: ops => .seq (.atom op) (block ops)

def blockCert {V : Type} (bank : Named.Allocation V) (base : ℕ) (ops : List (Named.Op V)) :
    {c : Returning (bank.limit base) ((block ops).lower bank base) (fun _ => True) //
      ∀ s, c.bound s ≤ ops.length} :=
  match ops with
  | [] => ⟨Returning.skip _, fun _ => le_rfl⟩
  | op :: tail =>
    let rest := blockCert bank base tail
    ⟨(Returning.atom _ (op.lower bank base)).seq rest.val (fun _ _ _ _ => trivial)
        (fun _ => tail.length) (fun _ _ z _ => rest.property z.2),
      fun _ => by change 1 + tail.length ≤ tail.length + 1; omega⟩

/-- Program shape shared by the deterministic pilots; the length is never unrolled. -/
structure LoopBlock (V : Type) where
  before : List (Named.Op V)
  guard : V
  body : List (Named.Op V)
  after : List (Named.Op V)

namespace LoopBlock
variable {V : Type} (x : LoopBlock V) (bank : Named.Allocation V) (base : ℕ)
def prefixText := Named.Stmt.seq (block x.before) (.whilePos x.guard (block x.body))
def text := Named.Stmt.seq x.prefixText (block x.after)

def steps (n : ℕ) := x.before.length + (n*(x.body.length+3)+3+x.after.length)
abbrev headCall := (blockCert bank base x.before).val
abbrev bodyCall := (blockCert bank base x.body).val
abbrev tailCall := (blockCert bank base x.after).val

end LoopBlock
end LinftySVP.Layered
