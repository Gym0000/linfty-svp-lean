import LinftySVP.Layered.Impl.Grid.PointerOps

/-! Transport a charged run to arbitrary heap and code addresses. The
certificate at each instruction records the live scalar and pointer registers. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Grid.PointerTypes
open Algorithm Structured ReturningHorizonBounds W06PlacedRun

def atEnv (table : Array Env) (pc : ℕ) : Env := table[pc]?.getD []

def rowOK (table : Array Env) (pc : ℕ) (i : Instr) : Bool :=
  let g := atEnv table pc
  allowed g i && (targets g pc i).all (fun next => restricts (outEnv g i) (atEnv table next))

def checkedFrom (table : Array Env) : ℕ → Program → Bool
  | _, [] => true
  | pc, i::tail => rowOK table pc i && checkedFrom table (pc+1) tail

private theorem checked_at {table : Array Env} {start : ℕ} {p : Program}
    (good : checkedFrom table start p=true) {k : ℕ} {i : Instr} (atPc : p[k]?=some i) :
    rowOK table (start+k) i=true := by
  induction p generalizing start k with
  | nil => simp at atPc
  | cons hd tail ih =>
    change (_ && checkedFrom table (start+1) tail)=true at good
    simp only [Bool.and_eq_true] at good
    cases k with
    | zero => obtain rfl := Option.some.inj atPc; exact good.1
    | succ k => simpa only [Nat.add_assoc,Nat.add_comm 1 k] using ih good.2 atPc

structure Across (table : Array Env) (d base start k : ℕ) (o s : State) : Prop where
  pc : s.pc=base+o.pc
  mem : Rep d (atEnv table o.pc) o.mem s.mem
  halted : s.halted=o.halted
  time : s.time ≤ start+o.time+k*overhead d base

private theorem ordinary {p : Program} {s : State} {g : Env} {i : Instr}
    (live : s.halted=false) (fetch : p[s.pc]?=some i) (ok : allowed g i=true) (v : Bool) :
    stepBit p s v=s.advance (instructionCost s.mem i) (i.exec s.pc s.mem).1 (i.exec s.pc s.mem).2 false := by
  cases i <;> simp_all [stepBit,allowed]

private theorem relocate_allowed {g : Env} {i : Instr} (b : ℕ) (h : allowed g i=true) :
    allowed g (relocate b i)=true := by cases i <;> exact h

private theorem next (front body : Program) {table : Array Env} (good : checkedFrom table 0 body=true)
    {d start k : ℕ} {o s : State} (h : Across table d front.length start k o s) (v : Bool) :
    Across table d front.length start (k+1) (stepBit body o v) (stepBit (placed front body) s v) := by
  have clock := h.time
  have more : s.time ≤ start+o.time+(k+1)*overhead d front.length := by rw [Nat.succ_mul]; omega
  by_cases on : o.halted=true
  · simpa only [stepBit,on,h.halted,↓reduceIte] using
      (show Across table d front.length start (k+1) o s from ⟨h.pc,h.mem,h.halted,more⟩)
  have live : o.halted=false := Bool.eq_false_iff.mpr on
  have atHigh := lookup front body o.pc
  rw [← h.pc] at atHigh
  cases fetch : body[o.pc]? with
  | none =>
    rw [fetch] at atHigh
    simp only [Option.map_none] at atHigh
    simp only [stepBit,h.halted,live,Bool.false_eq_true,↓reduceIte,fetch,atHigh]
    exact ⟨h.pc,h.mem,rfl,more⟩
  | some i =>
    rw [fetch] at atHigh
    simp only [Option.map_some] at atHigh
    have valid := checked_at good fetch
    simp only [Nat.zero_add,rowOK,Bool.and_eq_true,List.all_eq_true] at valid
    have one := PointerTypes.step _ i d front.length o.pc o.mem s.mem h.mem valid.1
    rw [ordinary live fetch valid.1 v,ordinary (h.halted.trans live) atHigh (relocate_allowed front.length valid.1) v]
    refine ⟨?_,?_,rfl,?_⟩
    · simpa only [FasterSVP.RAM.State.advance,h.pc] using one.destination
    · simpa only [FasterSVP.RAM.State.advance,h.pc] using one.memory.restrict (valid.2 _ one.target)
    · change s.time+instructionCost s.mem (relocate front.length i) ≤ start+(o.time+instructionCost o.mem i)+(k+1)*_
      rw [Nat.succ_mul]
      have cost := one.cost
      omega

private theorem invariant (front body : Program) {table : Array Env} (good : checkedFrom table 0 body=true)
    {d start : ℕ} (fuel spent : ℕ) (o s : State) (h : Across table d front.length start spent o s)
    {q : State × State} (hq : q ∈ (joint front body fuel o s).support) :
    Across table d front.length start (spent+fuel) q.1 q.2 := by
  induction fuel generalizing spent o s with
  | zero => obtain rfl := (PMF.mem_support_pure_iff ..).mp hq; exact h
  | succ k ih =>
    obtain ⟨v,_,after⟩ := (PMF.mem_support_bind_iff ..).mp hq
    exact (show spent+1+k=spent+(k+1) by omega) ▸ ih (spent+1) _ _ (next front body good h v) after

theorem transport (front body : Program) {table : Array Env} (good : checkedFrom table 0 body=true)
    {d : ℕ} (k : ℕ) (m : Memory) (s : State) (pc : s.pc=front.length) (live : s.halted=false)
    (mem : Rep d (atEnv table 0) m s.mem) {t : State} (ht : t ∈ (run (placed front body) k s).support) :
    ∃ u ∈ (run body k (init m)).support, Across table d front.length s.time k u t := by
  rw [←second front body k (init m) s] at ht
  obtain ⟨⟨u,_⟩,hu,rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
  have h : Across table d front.length s.time 0 (init m) s := ⟨by simpa [init,FasterSVP.RAM.init] using pc,mem,live,by simp [init,FasterSVP.RAM.init]⟩
  refine ⟨u,?_,by simpa only [Nat.zero_add] using invariant front body good k 0 (init m) s h hu⟩
  rw [←first front body k (init m) s]
  exact (PMF.mem_support_map_iff ..).mpr ⟨_,hu,rfl⟩

end LinftySVP.Layered.Main.Impl.Grid.PointerTypes
