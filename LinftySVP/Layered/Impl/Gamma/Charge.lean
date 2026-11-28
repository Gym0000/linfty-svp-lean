import LinftySVP.Layered.Impl.Kit

/-! A charged deterministic path with separate bounds for pointer operands
and the narrower operands of multiplication and division. -/

namespace LinftySVP.Layered.Main.Impl.Gamma.Charge
open Algorithm Structured Kit Constructors Resources ResourceRulesReturning LinkedBounds

def unit (w : Window) (b L : ℕ) : ℕ :=
  1 + 3*addressBits (max w.hi L) + 2*(w.env L).width + (b+1)^2

def arithmeticFits (b : ℕ) (m : Memory) : Instr → Prop
  | .mul _ x y | .ediv _ x y | .emod _ x y => bits (m x) ≤ b ∧ bits (m y) ≤ b
  | _ => True

structure Span (w : Window) (b L : ℕ) (p : Program) (s u : State) (k : ℕ) : Prop where
  run : run p k s = PMF.pure u
  «prefix» : PrefixBounds p s k w.hi (w.env L).width
  time : u.time ≤ s.time + unit w b L * k

theorem Span.join {w b L p s u v k j} (f : Span w b L p s u k) (g : Span w b L p u v j) :
    Span w b L p s v (k+j) := by
  refine ⟨by rw [run_add, f.run, PMF.pure_bind]; exact g.run,
    f.prefix.append f.run (fun t ht => (PMF.mem_support_pure_iff _ _).mp ht ▸ g.prefix), ?_⟩
  rw [Nat.mul_add]
  have := f.time
  have := g.time
  omega

def Steps (w : Window) (b : ℕ) (t : Text) (m u : Memory) (k : ℕ) : Prop :=
  ∀ s : State, s.mem = m → ∃ z : State, z.mem = u ∧ z.pc = s.pc + (lowered t).size ∧
    (s.halted = false → z.halted = false) ∧ ∀ p, s.halted = false →
      At p s.pc (fragment ctl (lowered t) s.pc) → ∀ L, s.pc+(lowered t).size ≤ L →
        Span w b L p s z k

private theorem cost_bound {w : Window} {b L : ℕ} {m : Memory} {i : Instr}
    (wide : FitsPrice (addressBits (max w.hi L)) (w.env L).width m i)
    (small : arithmeticFits b m i) : instructionCost m i ≤ unit w b L := by
  obtain ⟨addr,val⟩ := wide
  have widths : ∀ a ∈ pricedAddresses m i, addressBits a ≤ addressBits (max w.hi L) :=
    fun a ha => Nat.size_le.mpr (addr a ha)
  cases i <;> simp [pricedAddresses, memoryAddresses, operands, arithmeticFits] at widths val small <;>
    simp only [instructionCost, FasterSVP.RAM.Instr.cost, unit, pow_two]
  all_goals simp only [bits,addressBits] at *
  all_goals try omega
  all_goals
    have prod := Nat.mul_le_mul (Nat.add_le_add_right small.1 1) (Nat.add_le_add_right small.2 1)
    omega

private theorem op_bounds {w m op} (h : safeOp w m op) (L : ℕ) :
    WordRAM.Compiler.InstructionBounds w.hi (w.env L).width m op.instruction ∧
    FitsPrice (addressBits (max w.hi L)) (w.env L).width m op.instruction := by
  have read z hz := (h.2 z hz).trans (width_mono w L)
  have addr a ha := (h.1 a ha).trans_le (address_bound w.hi L)
  have localAddr := h.1
  cases op <;> simp_all [Op.instruction, WordRAM.Compiler.InstructionBounds, FitsPrice,
    pricedAddresses, memoryAddresses, operands]

namespace Steps

theorem skip (w : Window) (b : ℕ) (m : Memory) : Steps w b .skip m m 0 := by
  rintro s rfl
  refine ⟨s,rfl,(Nat.add_zero _).symm,id,fun _ _ _ _ _ => ⟨rfl,?_,by simp⟩⟩
  intro j hj
  omega

theorem atom {w b m} (op : Named.Op (Fin 256)) (det : ∀ d, op.lower bank 0 ≠ .fairBit d)
    (safe : safeOp w m (op.lower bank 0)) (small : arithmeticFits b m (op.lower bank 0).instruction) :
    Steps w b (.atom op) m ((op.lower bank 0).eval m false) 1 := by
  rintro s rfl
  let c := Deterministic.atom ctl (op.lower bank 0) det
  refine ⟨c.result s,Deterministic.atom_memory ..,c.result_pc s,c.result_running s,?_⟩
  intro prog live placed L _
  obtain ⟨bounds,paid⟩ := op_bounds safe L
  refine ⟨c.correct _ _ live placed,one _ _ _ _ _ ?_ bounds,?_⟩
  · simpa [fragment,locations,Event.instruction,Named.Stmt.lower] using placed 0
      (by simp [fragment,locations,Named.Stmt.lower])
  · simpa [c] using Nat.add_le_add_left (cost_bound paid small) s.time

theorem seq {w b a d m u v k j} (f : Steps w b a m u k) (g : Steps w b d u v j) :
    Steps w b (.seq a d) m v (k+j) := by
  intro s hs
  obtain ⟨z,hm,hpc,hl,hz⟩ := f s hs
  obtain ⟨y,hy,ypc,yl,hr⟩ := g z hm
  refine ⟨y,hy,by rw [ypc,hpc]; exact Nat.add_assoc ..,yl ∘ hl,?_⟩
  intro prog live placed L place
  change s.pc+((lowered a).size+(lowered d).size) ≤ L at place
  exact (hz prog live placed.first L (by omega)).join
    (hr prog (hl live) (hpc ▸ placed.second) L (by omega))

private theorem testSpan {w b L p s r target}
    (live : s.halted = false) (placed : p[s.pc]? = some (.jmpPos r target))
    (targetBound : target ≤ L) (reg : r < w.hi) (word : bits (s.mem r) ≤ (w.env 0).width) :
    Span w b L p s (testState r target s) 1 := by
  have a : max w.hi L < 2^addressBits (max w.hi L) := Nat.lt_size_self _
  have fits : FitsPrice (addressBits (max w.hi L)) (w.env L).width s.mem (.jmpPos r target) := by
    simpa [FitsPrice,pricedAddresses,operands] using And.intro
      (And.intro ((reg.le.trans (le_max_left ..)).trans_lt a) ((targetBound.trans (le_max_right ..)).trans_lt a))
      (word.trans (width_mono w L))
  refine ⟨test_run live placed,one _ _ _ _ _ placed reg,?_⟩
  rw [Nat.mul_one]
  exact Nat.add_le_add_left (cost_bound fits (by trivial)) s.time

private theorem transferSpan {w b L p s target}
    (live : s.halted = false) (placed : At p s.pc [.const ctl 1,.jmpPos ctl target])
    (targetBound : target ≤ L) (reg : ctl < w.hi) : Span w b L p s (transfer ctl target s) 2 := by
  have hw : 1 ≤ (w.env L).width := by simp [Window.env]
  have addr := reg.trans_le (address_bound w.hi L)
  have ta : target < 2^addressBits (max w.hi L) :=
    targetBound.trans_lt ((le_max_right w.hi L).trans_lt (Nat.lt_size_self _))
  have word : bits (1 : ℤ) ≤ (w.env L).width := hw
  have first := @cost_bound w b L s.mem (.const ctl 1) (by
    simpa [FitsPrice,pricedAddresses,memoryAddresses,operands] using And.intro addr word) (by trivial)
  have second := @cost_bound w b L (s.mem.update ctl 1) (.jmpPos ctl target) (by
    simpa [FitsPrice,pricedAddresses,operands] using And.intro (And.intro addr ta) word) (by trivial)
  refine ⟨run_transfer _ _ _ _ live placed,transfer_prefix _ _ _ _ _ _ live placed reg hw,?_⟩
  change s.time + instructionCost s.mem (.const ctl 1) +
    instructionCost (s.mem.update ctl 1) (.jmpPos ctl target) ≤ _
  omega

theorem ifTrue {w b r a d m u k} (h : 0 < m r.val) (reg : ctl < w.hi)
    (word : bits (m r.val) ≤ (w.env 0).width) (yes : Steps w b a m u k) :
    Steps w b (.ifPos r a d) m u (1+k) := by
  rintro s rfl
  let x := testState r.val (s.pc+(lowered d).size+3) s
  have pc : x.pc = s.pc+(lowered d).size+3 := by simp [x,testState_pc,h]
  obtain ⟨y,hy,ypc,yl,go⟩ := yes x rfl
  refine ⟨y,hy,by rw [ypc,pc]; change _ = s.pc+((lowered a).size+(lowered d).size+3); omega,
    fun _ => yl rfl,?_⟩
  intro prog live placed L bound
  change s.pc+((lowered a).size+(lowered d).size+3) ≤ L at bound
  obtain ⟨head,_,_,branch⟩ := Returning.if_parts placed
  change prog[s.pc]? = some (.jmpPos (bank.address 0 r) (s.pc+(lowered d).size+3)) at head
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  exact (testSpan (w := w) (b := b) (L := L) live head (by omega) (r.isLt.trans reg) word).join
    (go prog rfl (pc ▸ branch) L (by omega))

theorem ifFalse {w b r a d m u k} (h : ¬0 < m r.val) (reg : ctl < w.hi)
    (word : bits (m r.val) ≤ (w.env 0).width) (no : Steps w b d m u k) :
    Steps w b (.ifPos r a d) m (u.update ctl 1) (1+k+2) := by
  rintro s rfl
  let x := testState r.val (s.pc+(lowered d).size+3) s
  have pc : x.pc = s.pc+1 := by simp [x,testState_pc,h]
  obtain ⟨y,hy,ypc,yl,go⟩ := no x rfl
  let target := s.pc+(lowered d).size+3+(lowered a).size
  refine ⟨transfer ctl target y,by simp [hy],by
    rw [transfer_pc]
    change target = s.pc+((lowered a).size+(lowered d).size+3)
    dsimp [target]; omega,fun _ => rfl,?_⟩
  intro prog live placed L bound
  change s.pc+((lowered a).size+(lowered d).size+3) ≤ L at bound
  obtain ⟨head,branch,back,_⟩ := Returning.if_parts placed
  change prog[s.pc]? = some (.jmpPos (bank.address 0 r) (s.pc+(lowered d).size+3)) at head
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  exact ((testSpan live head (by omega) (r.isLt.trans reg) word).join
    (go prog rfl (pc ▸ branch) L (by omega))).join
    (transferSpan (yl rfl) (by simpa only [ypc,pc,target] using back) (by dsimp [target]; omega) reg)

theorem whileDone {w b r body m} (off : ¬0 < m r.val) (reg : ctl < w.hi)
    (word : bits (m r.val) ≤ (w.env 0).width) : Steps w b (.whilePos r body) m (m.update ctl 1) 3 := by
  rintro s rfl
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+1 := by simp [x,testState_pc,off]
  let target := s.pc+(lowered body).size+5
  refine ⟨transfer ctl target x,rfl,by rw [transfer_pc]; rfl,fun _ => rfl,?_⟩
  intro prog live placed L bound
  change s.pc+((lowered body).size+5) ≤ L at bound
  obtain ⟨head,back,_,_⟩ := At.whileParts placed
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  exact (testSpan (w := w) (b := b) (L := L) live head (by omega) (r.isLt.trans reg) word).join
    (transferSpan rfl (pc ▸ back) (by dsimp [target]; omega) reg)

theorem whileMore {w b r body m u v k j} (pos : 0 < m r.val) (reg : ctl < w.hi)
    (word : bits (m r.val) ≤ (w.env 0).width) (bodyPath : Steps w b body m u k)
    (rest : Steps w b (.whilePos r body) (u.update ctl 1) v j) :
    Steps w b (.whilePos r body) m v (1+k+2+j) := by
  rintro s rfl
  let x := testState r.val (s.pc+3) s
  have pc : x.pc = s.pc+3 := by simp [x,testState_pc,pos]
  obtain ⟨y,hy,ypc,yl,bodyRun⟩ := bodyPath x rfl
  let back := transfer ctl s.pc y
  have bpc : back.pc = s.pc := transfer_pc ..
  obtain ⟨z,hz,zpc,zl,loopRun⟩ := rest back (by simp [back,hy])
  refine ⟨z,hz,by rwa [bpc] at zpc,fun _ => zl rfl,?_⟩
  intro prog live placed L bound
  obtain ⟨head,_,branch,edge⟩ := At.whileParts placed
  rw [show bank.address 0 r = r.val from Nat.zero_add _] at head
  have big : s.pc+((lowered body).size+5) ≤ L := bound
  exact (((testSpan (w := w) (b := b) (L := L) live head (by omega) (r.isLt.trans reg) word).join
    (bodyRun prog rfl (pc ▸ branch) L (by omega))).join
    (transferSpan (yl rfl) (by simpa only [ypc,pc] using edge) (by omega) reg)).join
    (loopRun prog rfl (bpc ▸ placed) L (bpc ▸ bound))

theorem toSteps {w b t m u k} (h : Steps w b t m u k)
    (price : ∀ L, unit w b L ≤ w.unit L) : Kit.Steps w t m u k := by
  intro s he
  obtain ⟨z,hm,hpc,hl,go⟩ := h s he
  refine ⟨z,hm,hpc,hl,?_⟩
  intro prog live placed L bound
  have span := go prog live placed L bound
  exact ⟨span.run,span.prefix,span.time.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (price L)) _)⟩

end Steps

def smallBlock (b : ℕ) : Ops → Memory → Prop
  | [], _ => True
  | op :: ops, m => arithmeticFits b m (op.lower bank 0).instruction ∧
      smallBlock b ops ((op.lower bank 0).eval m false)

theorem Steps.block {w b m} (ops : Ops) (safe : safeBlock w ops m) (small : smallBlock b ops m) :
    Steps w b (Layered.block ops) m (evalBlock ops m) ops.length := by
  induction ops generalizing m with
  | nil => exact Steps.skip w b m
  | cons op ops ih =>
    simpa only [Layered.block,evalBlock,List.length_cons,Nat.add_comm 1] using
      (Steps.atom op safe.1 safe.2.1 small.1).seq (ih safe.2.2 small.2)

end LinftySVP.Layered.Main.Impl.Gamma.Charge
