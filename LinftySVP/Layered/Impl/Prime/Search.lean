import LinftySVP.Layered.Impl.Prime.Trial

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Model Kit Pilot

/-- Original search parameters after reading and processing the C3 packet. -/
structure Prepared (Y T R retries : ℕ) (m : Memory) : Prop where
  one : m 3 = 1
  two : m 4 = 2
  zero : m 5 = 0
  lower : m 10 = Y
  trials : m 11 = T
  rounds : m 12 = R
  attempts : m 32 = retries

def drawInit : Ops := [.const 240 30,.const 241 31,.const 242 32,.const 243 33,
  .const 244 0,.const 245 0,.const 246 0,.const 247 0,.const 248 0,.const 249 0,
  .const 250 0,.const 251 0,.const 252 0,.const 253 0,.const 254 0,.const 255 0,
  .const 14 (-1),.const 33 0]

def search : Text := .seq (block drawInit) (.whilePos 11 trial)
def searchCells : Finset ℕ := trialCells ∪ Finset.Ico 240 256

def readPrime (m : Memory) : Answer ℕ :=
  if m 14 = 0 then .ok (m 20).toNat else if m 14 = -3 then .error .random else .error .prime

def reported (y : Answer ℕ) (u : Memory) : Prop :=
  match y with
  | .ok p => u 14 = 0 ∧ u 20 = p
  | .error .random => u 14 = -3
  | .error .prime => u 14 = -1
  | _ => False

private def nextTrial (n S Y R k : ℕ) : Answer (Option ℕ) → PMF (Answer ℕ)
  | .error e => PMF.pure (.error e)
  | .ok (some p) => PMF.pure (.ok p)
  | .ok none => (primeLoop n S Y R k).value

private theorem prime_step (n S Y R k : ℕ) :
    (trialLaw n S Y R).bind (nextTrial n S Y R k) = (primeLoop n S Y R (k+1)).value := by
  rw [trialLaw,PMF.bind_bind,primeLoop,andThen,Comp.value_bind]
  apply bind_congr_support
  intro c _
  cases c with
  | error e => simp [afterDraw,nextTrial]
  | ok a =>
    simp only [afterDraw,PMF.bind_map,andThen,Comp.value_bind]
    apply bind_congr_support
    intro ans _
    cases ans with
    | error e => simp [Function.comp_apply,candidateResult,nextTrial]
    | ok b => cases b <;> simp [Function.comp_apply,candidateResult,nextTrial]

private structure SearchInv (x : Memory) (T : ℕ) (m : Memory) : Prop where
  frame : SameOutside trialCells x m
  nonneg : 0 ≤ m 11
  left : (m 11).toNat ≤ T
  tag : m 14 = -1 ∨ (m 14 = -3 ∧ m 11 = 0) ∨ (m 14 = 0 ∧ m 11 = 0 ∧ 0 ≤ m 20)

private def searchFuture (n S Y R : ℕ) (m : Memory) : PMF (Answer ℕ) :=
  if m 14 = -1 then (primeLoop n S Y R (m 11).toNat).value else PMF.pure (readPrime m)

private theorem SearchInv.active {x T m} (h : SearchInv x T m) (pos : 0 < m 11) : m 14 = -1 := by
  rcases h.tag with a|a|a <;> omega

private theorem SearchInv.done {n S Y R x T m} (h : SearchInv x T m) (off : ¬0 < m 11) :
    let u := m.update ctl 1
    ((SameOutside trialCells x u ∧ u 11 = 0 ∧ reported (readPrime u) u) ∧
      searchFuture n S Y R m = PMF.pure (readPrime u)) := by
  have zero : m 11 = 0 := by have := h.nonneg; omega
  have same : SameOutside trialCells x (m.update 256 1) := h.frame.update (by decide) 1
  rcases h.tag with tag|⟨tag,_⟩|⟨tag,_,pos⟩
  all_goals simp [show ctl = 256 from rfl,Finsupp.update_apply,searchFuture,reported,readPrime,primeLoop,
    zero,tag,same, *]

private theorem SearchInv.more {n S Y R x T m v} (h : SearchInv x T m) (pos : 0 < m 11)
    (frame : SameOutside trialCells m v) (out : trialState ((m 11).toNat-1) (readTrial v) v) :
    let u := v.update ctl 1
    SearchInv x T u ∧ (u 11).toNat < (m 11).toNat ∧
      searchFuture n S Y R u = nextTrial n S Y R ((m 11).toNat-1) (readTrial v) := by
  have same := (h.frame.trans frame).update (by decide : ctl ∈ trialCells) 1
  have left := h.left
  cases hy : readTrial v with
  | error e =>
    rw [hy] at out
    cases e <;> try contradiction
    obtain ⟨count,tag⟩ := out
    refine ⟨⟨same,?_,?_,Or.inr (Or.inl ⟨?_,?_⟩)⟩,?_,?_⟩ <;>
      simp [show ctl = 256 from rfl,Finsupp.update_apply,count,tag,searchFuture,readPrime,nextTrial] <;> omega
  | ok o =>
    rw [hy] at out
    cases o with
    | none =>
      obtain ⟨count,tag⟩ := out
      refine ⟨⟨same,?_,?_,Or.inl ?_⟩,?_,?_⟩ <;>
        simp [show ctl = 256 from rfl,Finsupp.update_apply,count,tag,searchFuture,nextTrial] <;> omega
    | some p =>
      obtain ⟨count,tag,cand⟩ := out
      refine ⟨⟨same,?_,?_,Or.inr (Or.inr ⟨?_,?_,?_⟩)⟩,?_,?_⟩ <;>
        simp [show ctl = 256 from rfl,Finsupp.update_apply,count,tag,cand,searchFuture,readPrime,nextTrial] <;> omega

private def candidateIteration {w n S Y R T} (l : SearchLimits w n S Y R T) (x : Memory)
    (regs : BaseRegs (attempts n S) x) (endpoint : x 10 = Y) (rounds : x 12 = R) :
    Iteration (Answer (Option ℕ)) (Answer ℕ) w 11 trial (SearchLimits.trialMax l.bits (attempts n S) R) where
  inv := SearchInv x T
  outcome _ := trialLaw n S Y R
  read := readTrial
  bodyPost m v := SameOutside trialCells m v ∧ trialState ((m 11).toNat-1) (readTrial v) v
  body m h pos := by
    have positive : 0 < m 11 := pos
    have val : m 11 = (((m 11).toNat-1+1 : ℕ) : ℤ) := by omega
    have count : (m 11).toNat-1+1 ≤ T := by have := h.left; omega
    have base : BaseRegs (attempts n S) m := ⟨fun i => (h.frame _ (by cases i <;> decide)).trans (regs.bank i),
      (h.frame _ (by decide)).trans regs.retries,(h.frame _ (by decide)).trans regs.one,
      (h.frame _ (by decide)).trans regs.two,(h.frame _ (by decide)).trans regs.zero⟩
    exact trial_execution l _ count m base ((h.frame _ (by decide)).trans endpoint)
      ((h.frame _ (by decide)).trans rounds) (h.active positive) val
  final := searchFuture n S Y R
  decode := readPrime
  post v := SameOutside trialCells x v ∧ v 11 = 0 ∧ reported (readPrime v) v
  resume m := nextTrial n S Y R ((m 11).toNat-1)
  progress _ h pos _ hv := h.more pos hv.1 hv.2
  advance m h pos := by
    have positive : 0 < m 11 := pos
    have tail : (m 11).toNat-1+1 = (m 11).toNat := by omega
    simpa [searchFuture,h.active positive,tail] using prime_step n S Y R ((m 11).toNat-1)
  stop _ h off := h.done off
  bankRoom := l.bankRoom
  word m h := by
    change bits (m 11) ≤ _
    have eqn : (((m 11).toNat : ℕ) : ℤ) = m 11 := Int.toNat_of_nonneg h.nonneg
    exact eqn ▸ ((cast_bits_le h.left).trans l.trials)

private theorem setup {w n S Y R T} (l : SearchLimits w n S Y R T) (x : Memory)
    (h : Prepared Y T R (attempts n S) x) :
    let v := evalBlock drawInit x
    Steps w (block drawInit) x v 18 ∧ SameOutside searchCells x v ∧ BaseRegs (attempts n S) v ∧
      v 10 = Y ∧ v 12 = R ∧ v 11 = T ∧ v 14 = -1 := by
  have room := l.bankRoom
  have w33 : bits (33 : ℤ) ≤ (w.env 0).width := (cast_bits_le (by omega : 33 ≤ w.hi)).trans (by simp [Window.env]; omega)
  let touched := Finset.Ico 240 256 ∪ {14,33}
  have write : writesIn touched drawInit x := by
    simp [touched,drawInit,writesIn,Named.Op.lower,bank,Op.writeAddress]
  have frame := evalBlock_frame write
  have safe : safeBlock w drawInit x := by
    simp [drawInit,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands]
    repeat' apply And.intro
    all_goals first | omega | (apply (show _ ≤ 6 from by decide).trans w33)
  have allRegs : bankReady (evalBlock drawInit x) := by
    intro i
    cases i <;> simp [Draw.slot,CoordinateDraw.Reg.ctorIdx,Draw.port,Draw.params,CoordinateDraw.initialRegs,drawInit,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply] <;> rfl
  have tag : evalBlock drawInit x 14 = -1 := by
    simp [drawInit,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
  exact ⟨Steps.block _ safe,frame.mono (by decide),
    ⟨allRegs,(frame 32 (by decide)).trans h.attempts,(frame _ (by decide)).trans h.one,
      (frame _ (by decide)).trans h.two,(frame _ (by decide)).trans h.zero⟩,
    (frame _ (by decide)).trans h.lower,(frame _ (by decide)).trans h.rounds,(frame _ (by decide)).trans h.trials,tag⟩

/-- The same stopped execution gives the full primeLoop law, charged physical
prefixes, and the exact outside frame. It accepts arbitrary incoming scratch. -/
def search_execution {w n S Y R T} (l : SearchLimits w n S Y R T) (x : Memory)
    (h : Prepared Y T R (attempts n S) x) :
    Execution w search x (18+(T*(SearchLimits.trialMax l.bits (attempts n S) R+3)+3))
      (primeLoop n S Y R T).value readPrime
      (fun u => SameOutside searchCells x u ∧ u 11 = 0 ∧ reported (readPrime u) u) := by
  let v := evalBlock drawInit x
  obtain ⟨head,frame,regs,endpoint,rounds,count,tag⟩ := setup l x h
  let d := candidateIteration l v regs endpoint rounds
  have inv : SearchInv v T v := ⟨SameOutside.refl _ _,by change 0 ≤ (evalBlock drawInit x) 11; omega,
    by change ((evalBlock drawInit x) 11).toNat ≤ T; omega,Or.inl tag⟩
  have left : (v 11).toNat ≤ T := inv.left
  have f := d.execute v inv T left
  change Execution w _ v _ (searchFuture n S Y R v) readPrime
    (fun u => SameOutside trialCells v u ∧ u 11 = 0 ∧ reported (readPrime u) u) at f
  have vt : v 14 = -1 := tag
  have vc : v 11 = T := count
  simp only [searchFuture,vt,ite_true,vc,Int.toNat_natCast] at f
  exact (Execution.before head f).weaken le_rfl fun u hu =>
    ⟨frame.trans (hu.1.mono (by decide)),hu.2⟩

end LinftySVP.Layered.Main.Impl.Prime
