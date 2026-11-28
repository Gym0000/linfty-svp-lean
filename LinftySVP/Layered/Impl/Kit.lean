import LinftySVP.Layered.Main.Obligations

/-! Local certificate families, their injection into the fixed image, and
charged deterministic refinements. The fuel witness is chosen before `L`. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Kit
open Algorithm Structured Model
open scoped Classical

/-- A component can certify its own expression, before the parts table exists. -/
abbrev CodeCert (s : Image) (i : Id) (t : Text) :=
  ∀ (r : Reduction) (sm : SmallSolution s.cutoff.value) (a : Input) (w : Window)
    (q : Request a i), s.available r q w → Certificate t (protocol r sm a w q)

abbrev SlotCert (s : Image) (i : Id) := CodeCert s i (s.text i)

/-- Only the selected row of the certificate table occurs in a local proof. -/
def CodeRefines {s : Image} {i : Id} {t : Text} (c : CodeCert s i t)
    (r : Reduction) (sm : SmallSolution s.cutoff.value) : Prop :=
  ∀ a w q hc L, s.limit ≤ L → Contract (c r sm a w q hc) w L

/-- Transport both the text and its dependent execution through the owner's equation. -/
def install {s : Image} {i : Id} {t : Text} (ht : s.text i = t)
    (c : CodeCert s i t) : SlotCert s i := by
  subst t
  exact c

/-- An execution on a larger machine domain can use a protocol's existential entry. -/
def ofReturning {t : Text} (p : Protocol) {pre : Memory → Prop}
    (run : Returning ctl (lowered t) pre) (entry : ∀ m, p.entry m → pre m)
    (fuel : ℕ) (bound : ∀ s, p.entry s.mem → run.bound s ≤ fuel) : Certificate t p :=
  ⟨run.strengthen entry, fuel, bound⟩

/-- Deterministic model costs may depend on the logical input. The same physical
execution and arbitrary frame are used for decoding, time and the placed prefix. -/
theorem contractOfTriples {t : Text} {p : Protocol} (c : Certificate t p) (w : Window) (L : ℕ)
    (out : p.In → p.Out) (charge : p.In → ℕ)
    (model : ∀ x, p.model x = costed (charge x) (out x))
    (decode : ∀ y m, holds (p.post y) m → p.decode m = y)
    (tr : ∀ x, Triple c.exec (p.pre x) (p.post (out x)) (w.unit L * charge x) L (w.env L)) :
    Contract c w L := by
  apply Refines.per_input decode
  intro x _
  rw [show (fun _ : Unit => p.model x) = (fun _ => costed (charge x) (out x)) from funext (fun _ => model x)]
  exact Refines.ofTriple (fun _ : Unit => out x) (charge x) (fun _ => tr x) decode

open Constructors Resources ResourceRulesReturning LinkedBounds

/-- The trace consumes `k` real instructions at a known location in caller text.
`L` also bounds jump targets. The functional execution applies at any location. -/
structure Span (w : Window) (L : ℕ) (prog : Program) (s u : State) (k : ℕ) : Prop where
  run : run prog k s = PMF.pure u
  «prefix» : PrefixBounds prog s k w.hi (w.env L).width
  time : u.time ≤ s.time + w.unit L * k

theorem Span.join {w L prog s u v k j} (f : Span w L prog s u k) (g : Span w L prog u v j) :
    Span w L prog s v (k+j) := by
  refine ⟨by rw [run_add,f.run,PMF.pure_bind]; exact g.run,
    f.prefix.append f.run (fun t ht => (PMF.mem_support_pure_iff _ _).mp ht ▸ g.prefix),?_⟩
  rw [Nat.mul_add]; have := f.time; have := g.time; omega

/-- A deterministic path in fixed text. The return state is chosen before the
caller program and limit. Only the initial memory is fixed by this judgment. -/
def Steps (w : Window) (t : Text) (m u : Memory) (k : ℕ) : Prop :=
  ∀ s : State, s.mem = m → ∃ z : State, z.mem = u ∧ z.pc = s.pc + (lowered t).size ∧
    (s.halted = false → z.halted = false) ∧ ∀ prog, s.halted = false →
      At prog s.pc (fragment ctl (lowered t) s.pc) → ∀ L, s.pc+(lowered t).size ≤ L → Span w L prog s z k

/-- A component checks only the operands actually read. Scratch cells may
contain arbitrary words until initialized. -/
def safeOp (w : Window) (m : Memory) (op : Op) : Prop :=
  (∀ a ∈ memoryAddresses m op.instruction, a < w.hi) ∧
  ∀ z ∈ operands m op.instruction, bits z ≤ (w.env 0).width

theorem width_mono (w : Window) (L : ℕ) : (w.env 0).width ≤ (w.env L).width := by
  have h := Nat.size_le_size (le_max_left w.hi L)
  simpa [Window.env,addressBits,FasterSVP.RAM.bitsN] using Nat.add_le_add_right (Nat.add_le_add_left h w.width) 2

private theorem op_bounds {w m op} (h : safeOp w m op) (L : ℕ) :
    WordRAM.Compiler.InstructionBounds w.hi (w.env L).width m op.instruction ∧
    FitsPrice (addressBits (max w.hi L)) (w.env L).width m op.instruction := by
  have read z hz := (h.2 z hz).trans (width_mono w L)
  have addr a ha := (h.1 a ha).trans_le (address_bound w.hi L)
  have localAddr := h.1
  cases op <;> simp_all [Op.instruction,WordRAM.Compiler.InstructionBounds,FitsPrice,pricedAddresses,
    memoryAddresses,operands]

namespace Steps

theorem skip (w : Window) (m : Memory) : Steps w .skip m m 0 := by
  rintro s rfl
  refine ⟨s,rfl,(Nat.add_zero _).symm,id,fun _ _ _ _ _ => ⟨rfl,?_,by simp⟩⟩
  intro j hj; omega

theorem atom {w m} (op : Named.Op (Fin 256)) (det : ∀ d, op.lower bank 0 ≠ .fairBit d)
    (safe : safeOp w m (op.lower bank 0)) : Steps w (.atom op) m ((op.lower bank 0).eval m false) 1 := by
  rintro s rfl
  let c := Deterministic.atom ctl (op.lower bank 0) det
  refine ⟨c.result s,Deterministic.atom_memory ..,c.result_pc s,c.result_running s,?_⟩
  intro prog live placed L _
  obtain ⟨bounds,paid⟩ := op_bounds safe L
  refine ⟨c.correct _ _ live placed,one _ _ _ _ _ ?_ bounds,?_⟩
  · simpa [fragment,locations,Event.instruction,Named.Stmt.lower] using placed 0 (by simp [fragment,locations,Named.Stmt.lower])
  · simpa [c,Window.unit] using Nat.add_le_add_left (cost_le_price paid) s.time

theorem seq {w a b m u v k j} (f : Steps w a m u k) (g : Steps w b u v j) :
    Steps w (.seq a b) m v (k+j) := by
  intro s hs
  obtain ⟨z,hm,hpc,hl,hz⟩ := f s hs
  obtain ⟨y,hy,ypc,yl,hr⟩ := g z hm
  refine ⟨y,hy,by rw [ypc,hpc]; exact Nat.add_assoc ..,yl ∘ hl,?_⟩
  intro prog live placed L place
  change s.pc+((lowered a).size+(lowered b).size) ≤ L at place
  exact (hz prog live placed.first L (by omega)).join
    (hr prog (hl live) (hpc ▸ placed.second) L (by omega))

private theorem testSpan {w : Window} {L : ℕ} {p : Program} {s : State} {r target : ℕ}
    (live : s.halted = false) (placed : p[s.pc]? = some (.jmpPos r target))
    (targetBound : target ≤ L) (reg : r < w.hi) (word : bits (s.mem r) ≤ (w.env 0).width) :
    Span w L p s (testState r target s) 1 := by
  have a := (Nat.size_le.mp (le_refl (addressBits (max w.hi L))))
  change max w.hi L < 2^addressBits (max w.hi L) at a
  have fits : FitsPrice (addressBits (max w.hi L)) (w.env L).width s.mem (.jmpPos r target) := by
    simpa [FitsPrice,pricedAddresses,operands] using And.intro
      (And.intro ((reg.le.trans (le_max_left ..)).trans_lt a) ((targetBound.trans (le_max_right ..)).trans_lt a))
      (word.trans (width_mono w L))
  refine ⟨test_run live placed,one _ _ _ _ _ placed reg,?_⟩
  rw [Nat.mul_one]
  exact Nat.add_le_add_left (cost_le_price fits) s.time

private theorem transferSpan {w : Window} {L : ℕ} {p : Program} {s : State} {target : ℕ}
    (live : s.halted = false) (placed : At p s.pc [.const ctl 1,.jmpPos ctl target])
    (targetBound : target ≤ L) (reg : ctl < w.hi) : Span w L p s (transfer ctl target s) 2 := by
  have hw : 1 ≤ (w.env L).width := by simp [Window.env]
  have addr := (reg.trans_le (address_bound w.hi L))
  have oneWord : bits (1:ℤ) ≤ (w.env L).width := hw
  have ta : target < 2^addressBits (max w.hi L) := targetBound.trans_lt ((le_max_right w.hi L).trans_lt (Nat.size_le.mp (le_refl _)))
  have first := @cost_le_price (addressBits (max w.hi L)) (w.env L).width s.mem (.const ctl 1) (by
    simpa [FitsPrice,pricedAddresses,memoryAddresses,operands] using And.intro addr oneWord)
  have second := @cost_le_price (addressBits (max w.hi L)) (w.env L).width (s.mem.update ctl 1) (.jmpPos ctl target) (by
    simpa [FitsPrice,pricedAddresses,operands] using And.intro (And.intro addr ta) oneWord)
  refine ⟨run_transfer _ _ _ _ live placed,transfer_prefix _ _ _ _ _ _ live placed reg hw,?_⟩
  change s.time + instructionCost s.mem (.const ctl 1) + instructionCost (s.mem.update ctl 1) (.jmpPos ctl target) ≤ _
  unfold Window.unit; omega

theorem ifTrue {w r a b m u k} (h : 0 < m r.val) (reg : ctl < w.hi)
    (word : bits (m r.val) ≤ (w.env 0).width) (yes : Steps w a m u k) :
    Steps w (.ifPos r a b) m u (1+k) := by
  rintro s rfl
  let x := testState r.val (s.pc+(lowered b).size+3) s
  have pc : x.pc = s.pc+(lowered b).size+3 := by simp [x,testState_pc,h]
  obtain ⟨y,hy,ypc,yl,run⟩ := yes x rfl
  refine ⟨y,hy,by rw [ypc,pc]; change _ = s.pc+((lowered a).size+(lowered b).size+3); omega,fun _ => yl rfl,?_⟩
  intro prog live placed L bound
  change s.pc+((lowered a).size+(lowered b).size+3) ≤ L at bound
  obtain ⟨head,_,_,branch⟩ := Returning.if_parts placed
  have rr : r.val < w.hi := r.isLt.trans reg
  change prog[s.pc]? = some (.jmpPos (bank.address 0 r) (s.pc+(lowered b).size+3)) at head
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  exact (testSpan (w := w) (L := L) live head (by omega) rr word).join (run prog rfl (pc ▸ branch) L (by omega))

theorem ifFalse {w r a b m u k} (h : ¬0 < m r.val) (reg : ctl < w.hi)
    (word : bits (m r.val) ≤ (w.env 0).width) (no : Steps w b m u k) :
    Steps w (.ifPos r a b) m (u.update ctl 1) (1+k+2) := by
  rintro s rfl
  let x := testState r.val (s.pc+(lowered b).size+3) s
  have pc : x.pc = s.pc+1 := by simp [x,testState_pc,h]
  obtain ⟨y,hy,ypc,yl,run⟩ := no x rfl
  let target := s.pc+(lowered b).size+3+(lowered a).size
  refine ⟨transfer ctl target y,by simp [hy],by rw [transfer_pc]; change target = s.pc+((lowered a).size+(lowered b).size+3); dsimp [target]; omega,fun _ => rfl,?_⟩
  intro prog live placed L bound
  change s.pc+((lowered a).size+(lowered b).size+3) ≤ L at bound
  obtain ⟨head,branch,back,_⟩ := Returning.if_parts placed
  have rr : r.val < w.hi := r.isLt.trans reg
  change prog[s.pc]? = some (.jmpPos (bank.address 0 r) (s.pc+(lowered b).size+3)) at head
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  exact ((testSpan (w := w) (L := L) live head (by omega) rr word).join (run prog rfl (pc ▸ branch) L (by omega))).join
    (transferSpan (yl rfl) (by simpa only [ypc,pc,target] using back) (by dsimp [target]; omega) reg)

theorem whileDone {w r body m} (off : ¬0 < m r.val) (reg : ctl < w.hi)
    (word : bits (m r.val) ≤ (w.env 0).width) : Steps w (.whilePos r body) m (m.update ctl 1) 3 := by
  rintro s rfl
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+1 := by simp [x,testState_pc,off]
  let target := s.pc+(lowered body).size+5
  refine ⟨transfer ctl target x,rfl,by rw [transfer_pc]; change _ = s.pc+((lowered body).size+5); dsimp [target]; omega,fun _ => rfl,?_⟩
  intro prog live placed L bound
  change s.pc+((lowered body).size+5) ≤ L at bound
  obtain ⟨head,back,_,_⟩ := At.whileParts placed
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  exact (testSpan (w := w) (L := L) live head (by omega) (r.isLt.trans reg) word).join
    (transferSpan rfl (pc ▸ back) (by dsimp [target]; omega) reg)

theorem whileMore {w r body m u v k j} (pos : 0 < m r.val) (reg : ctl < w.hi)
    (word : bits (m r.val) ≤ (w.env 0).width) (step : Steps w body m u k)
    (rest : Steps w (.whilePos r body) (u.update ctl 1) v j) : Steps w (.whilePos r body) m v (1+k+2+j) := by
  rintro s rfl
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+3 := by simp [x,testState_pc,pos]
  obtain ⟨y,hy,ypc,yl,bodyRun⟩ := step x rfl
  let back := transfer ctl s.pc y
  have bpc : back.pc = s.pc := transfer_pc ..
  obtain ⟨z,hz,zpc,zl,loopRun⟩ := rest back (by simp [back,hy])
  refine ⟨z,hz,by rwa [bpc] at zpc,fun _ => zl rfl,?_⟩
  intro prog live placed L bound
  obtain ⟨head,_,branch,edge⟩ := At.whileParts placed
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  have big : s.pc+((lowered body).size+5) ≤ L := bound
  exact (((testSpan (w := w) (L := L) live head (by omega) (r.isLt.trans reg) word).join
    (bodyRun prog rfl (pc ▸ branch) L (by omega))).join
    (transferSpan (yl rfl) (by simpa only [ypc,pc] using edge) (by omega) reg)).join
    (loopRun prog rfl (bpc ▸ placed) L (bpc ▸ bound))

end Steps

abbrev Ops := List (Named.Op (Fin 256))

def evalBlock : Ops → Memory → Memory
  | [], m => m
  | op :: ops, m => evalBlock ops ((op.lower bank 0).eval m false)

def safeBlock (w : Window) : Ops → Memory → Prop
  | [], _ => True
  | op :: ops, m => (∀ d, op.lower bank 0 ≠ .fairBit d) ∧ safeOp w m (op.lower bank 0) ∧
      safeBlock w ops ((op.lower bank 0).eval m false)

theorem Steps.block {w m} (ops : Ops) (safe : safeBlock w ops m) : Steps w (Layered.block ops) m (evalBlock ops m) ops.length := by
  induction ops generalizing m with
  | nil => exact Steps.skip w m
  | cons op ops ih => simpa only [Layered.block,evalBlock,List.length_cons,Nat.add_comm 1] using
      (Steps.atom op safe.1 safe.2.1).seq (ih safe.2.2)

/-- The fuel ceiling is uniform over all entry memories, including all logical
inputs of this protocol. The trace may vary with the actual entry memory. -/
structure Realization (t : Text) (p : Protocol) (w : Window) (out : p.In → p.Out) (charge : p.In → ℕ) where
  ceiling : ℕ
  paths : ∀ m, p.entry m → ∃ u k, Steps w t m u k ∧ k ≤ ceiling ∧
    ∀ x F, holds (p.pre x ∗ F) m → holds (p.post (out x) ∗ F) u ∧ k ≤ charge x

namespace Realization
variable {t p w out charge} (h : Realization t p w out charge)

private def atEntry (s : State) (entry : p.entry s.mem) : ℕ × State :=
  let trace := h.paths s.mem entry
  let machine := trace.choose_spec.choose_spec.1 s rfl
  (trace.choose_spec.choose,machine.choose)

private def result (s : State) := if hs : p.entry s.mem then h.atEntry s hs else (0,s)

private theorem returned (s : State) (entry : p.entry s.mem) :
    let z := h.result s
    z.1 ≤ h.ceiling ∧ z.2.pc = s.pc+(lowered t).size ∧ (s.halted = false → z.2.halted = false) ∧
    (∀ x F, holds (p.pre x ∗ F) s.mem → holds (p.post (out x) ∗ F) z.2.mem ∧ z.1 ≤ charge x) ∧
    ∀ prog, s.halted = false → At prog s.pc (fragment ctl (lowered t) s.pc) →
      ∀ L, s.pc+(lowered t).size ≤ L → Span w L prog s z.2 z.1 := by
  let trace := h.paths s.mem entry
  let machine := trace.choose_spec.choose_spec.1 s rfl
  have ret := machine.choose_spec
  simp only [result,dite_eq_left entry,atEntry]
  exact ⟨trace.choose_spec.choose_spec.2.1,ret.2.1,ret.2.2.1,
    fun x F hf => ret.1.symm ▸ trace.choose_spec.choose_spec.2.2 x F hf,ret.2.2.2⟩

def certificate : Certificate t p where
  exec := {
    law := fun s => PMF.pure (h.result s)
    bound := fun s => (h.result s).1
    within := by intro s _ z hz; obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz; exact le_rfl
    return_pc := by intro s he z hz; obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz; exact (h.returned s he).2.1
    running := by intro s he live z hz; obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz; exact (h.returned s he).2.2.1 live
    correct := by
      intro prog s fuel he live placed enough
      obtain ⟨_,_,_,_,run⟩ := h.returned s he
      rw [show fuel = (h.result s).1 + (fuel - (h.result s).1) from (Nat.add_sub_of_le enough).symm,
        run_add,(run prog live placed _ le_rfl).run,PMF.pure_bind,PMF.pure_bind,Nat.add_sub_cancel_left] }
  ceiling := h.ceiling
  bounded s he := (h.returned s he).1

theorem contract (L : ℕ) (model : ∀ x, p.model x = costed (charge x) (out x))
    (decode : ∀ y m, holds (p.post y) m → p.decode m = y) : Contract h.certificate w L := by
  apply contractOfTriples _ _ _ out charge model decode
  intro x
  refine ⟨fun _ hs => ⟨x,hs⟩,?_,?_,?_⟩
  · intro s F hs z hz
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    exact ((h.returned s ⟨x,holds_left hs⟩).2.2.2.1 x F hs).1
  · intro s F hs live place z hz
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz
    have ret := h.returned s ⟨x,holds_left hs⟩
    let prog := List.replicate s.pc (.halt : Instr) ++ fragment ctl (lowered t) s.pc
    exact (ret.2.2.2.2 prog live (by simpa [prog] using (At.self prog).right) L place).time.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (ret.2.2.2.1 x F hs).2) _)
  · intro prog s F hs live placed place cells width hc hw
    have span := (h.returned s ⟨x,holds_left hs⟩).2.2.2.2 prog live placed L place
    exact Continues.pure span.run (span.prefix.mono hc hw)

end Realization

/-- A packet owns the bank, the separate break cell and its own window.
Addresses in a caller's parked interval remain available to a frame. -/
def footprint (w : Window) := Finset.range 258 ∪ Finset.Ico w.ptr w.hi

def HasDomain (h : Heap) (d : Finset ℕ) := ∀ i, (h i).isSome ↔ i ∈ d

private theorem domain_slice (d : Finset ℕ) (f : ℕ → ℤ) : HasDomain (Heap.slice d f) d := by
  intro i; by_cases hi : i ∈ d <;> simp [Heap.slice,hi]

private theorem domain_union {f g : Heap} {d e : Finset ℕ} (hf : HasDomain f d) (hg : HasDomain g e) :
    HasDomain (fun i => (f i).or (g i)) (d ∪ e) := by
  intro i
  rw [Finset.mem_union,← hf i,← hg i]
  cases he : f i <;> simp [he]

private theorem domain_eq (w : Window) (len : ℕ) (room : w.ptr+len+1 ≤ w.hi) :
    footprint w = bankFootprint bank 0 ∪ (cellRange w.ptr (len+1) ∪
      ({257} ∪ cellRange (w.ptr+len+1) (w.hi-(w.ptr+len+1)))) := by
  ext i
  simp only [footprint,bankFootprint,Named.Allocation.cells,Finset.mem_insert,Finset.mem_union,
    Finset.mem_range,Finset.mem_Ico,Finset.mem_singleton,cellRange]
  change _ ↔ (i = 256 ∨ 0 ≤ i ∧ i < 256) ∨ _
  omega

theorem packet_domain {w xs h} (hp : packet w xs h) : HasDomain h (footprint w) := by
  obtain ⟨v,_,b,_,hb,⟨arr,_,ha,pool,_,rfl⟩,_,rfl⟩ := hp
  rw [pool_parts] at pool
  obtain ⟨room,c,_,hc,⟨j,rfl⟩,_,rfl⟩ := pool
  rw [domain_eq _ _ room]
  apply domain_union
  · obtain ⟨f,hf⟩ := hb.1
    simpa [hf,bankFootprint] using domain_slice (bankFootprint bank 0) f
  · apply domain_union
    · rw [show arr = _ from ha]; exact domain_slice _ _
    · apply domain_union
      · rw [show c = _ from hc]; exact domain_slice _ _
      · exact domain_slice _ _

/-- Observable packet data on a physical memory. Register contents other than
0, 1 and 2, and all words beyond the break, are unconstrained. -/
structure PacketData (w : Window) (xs : List ℤ) (m : Memory) : Prop where
  base : m 0 = w.ptr
  brkReg : m 1 = 257
  top : m 2 = w.hi
  brk : m 257 = (w.ptr+xs.length+1 : ℕ)
  room : w.ptr+xs.length+1 ≤ w.hi
  head : m w.ptr = xs.length
  word : ∀ i (hi : i < xs.length), m (w.ptr+1+i) = xs[i]

theorem packetData {w xs m} (hp : holds (packet w xs) m) : PacketData w xs m := by
  obtain ⟨d,v,hv,parts⟩ := hp
  have all : holds (Regs bank 0 v ∗ IsArray w.ptr ((xs.length : ℤ)::xs) ∗ Pool 257 (w.ptr+xs.length+1) w.hi) m := ⟨d,parts⟩
  have banked := holds_left all
  have arr := holds_left (holds_right all)
  obtain ⟨f,hf⟩ := holds_right (holds_right all)
  rw [pool_parts] at hf
  have cell := holds_left (show holds _ m from ⟨f,hf.2⟩)
  refine ⟨(regs_read banked 0 (by simp)).trans hv.1,(regs_read banked 1 (by simp)).trans hv.2.1,
    (regs_read banked 2 (by simp)).trans hv.2.2,point_value cell,hf.1,?_,?_⟩
  · simpa using holds_read arr (fun _ h => array_value h (i := 0) (by simp))
  · intro i hi
    simpa [Nat.add_assoc,Nat.add_comm 1 i] using holds_read arr (fun _ h => array_value h (i := i+1) (by simpa using hi))

theorem PacketData.packet {w xs m} (h : PacketData w xs m) : packet w xs (Heap.slice (footprint w) m) := by
  have above := w.above
  have cell : (257 ↦ₕ (w.ptr+xs.length+1 : ℕ)) (Heap.slice {257} m) :=
    Heap.slice_congr (fun i hi => by obtain rfl := Finset.mem_singleton.mp hi; exact_mod_cast h.brk)
  let vals := fun r : Fin 256 => m r.val
  have regs : Regs bank 0 vals (Heap.slice (bankFootprint bank 0) m) := by
    simpa [Regs,bankFootprint] using (slice_regs (bank := bank) (holes := ∅) (fun r _ => by simp [bank,vals]))
  have arr : IsArray w.ptr ((xs.length : ℤ)::xs) (Heap.slice (cellRange w.ptr (xs.length+1)) m) := by
    apply Heap.slice_congr
    intro i hi
    obtain ⟨lo,lt⟩ := Finset.mem_Ico.mp hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
    cases j with
    | zero => simpa using h.head
    | succ j =>
      have hj : j < xs.length := by omega
      simpa [Nat.add_assoc,Nat.add_comm 1 j,hj] using h.word j hj
  refine ⟨vals,⟨h.base,h.brkReg,h.top⟩,?_⟩
  rw [domain_eq w xs.length h.room,pool_parts]
  simp only [h.room,true_and]
  refine slice_sep ?_ regs ?_
  · apply Finset.disjoint_left.mpr
    intro i hi
    change i ∈ insert 256 (Finset.Ico 0 256) at hi
    simp only [Finset.mem_insert,Finset.mem_Ico] at hi
    simp [cellRange]; omega
  refine slice_sep ?_ arr ?_
  · apply Finset.disjoint_left.mpr
    intro i hi
    obtain ⟨lo,lt⟩ := Finset.mem_Ico.mp hi
    simp [cellRange]; omega
  refine slice_sep ?_ cell ⟨m,rfl⟩
  simp [cellRange]; omega

/-- Replace a known physical slice after a run while retaining the caller's
exact disjoint heap. The new assertion may consume the entire slice. -/
theorem replaceSlice {P Q F : HProp} {m u : Memory} {d : Finset ℕ} (hs : holds (P ∗ F) m)
    (dom : ∀ h, P h → HasDomain h d) (same : SameOutside d m u) (post : Q (Heap.slice d u)) : holds (Q ∗ F) u := by
  obtain ⟨whole,l,f,hl,hf,dis,eq⟩ := hs
  refine ⟨whole,Heap.slice d u,f,post,hf,?_,?_⟩
  · intro i
    by_cases hi : i ∈ d
    · exact Or.inr ((dis i).resolve_left (Option.isSome_iff_ne_none.mp ((dom l hl i).mpr hi)))
    · exact Or.inl (by simp [Heap.slice,hi])
  · funext i
    have atI := congrFun eq i
    by_cases hi : i ∈ d
    · have light := (dom l hl i).mpr hi
      have mem : i ∈ whole := by
        by_contra hn
        obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp light
        simp [Heap.slice,hn,hz] at atI
      simp [Heap.slice,hi,mem]
    · have empty : l i = none := not_not.mp (fun hn => hi ((dom l hl i).mp (Option.isSome_iff_ne_none.mpr hn)))
      simpa [Heap.slice,hi,empty,same i hi] using atI

def writesIn (d : Finset ℕ) : Ops → Memory → Prop
  | [], _ => True
  | op :: ops, m => (op.lower bank 0).writeAddress m ∈ d ∧ writesIn d ops ((op.lower bank 0).eval m false)

theorem evalBlock_frame {d ops m} (h : writesIn d ops m) : SameOutside d m (evalBlock ops m) := by
  induction ops generalizing m with
  | nil => exact SameOutside.refl d m
  | cons op ops ih =>
    apply SameOutside.trans _ (ih h.2)
    intro i hi
    exact (op.lower bank 0).eval_preserves m false i (fun eq => hi (eq ▸ h.1))

end LinftySVP.Layered.Main.Impl.Kit
