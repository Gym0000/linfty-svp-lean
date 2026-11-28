import LinftySVP.Layered.Impl.Kit
import LinftySVP.Layered.Impl.Prime.Arithmetic

/-! Physical Miller–Rabin base test. Registers 20 and 21 hold the candidate
and base. Register 27 returns the Boolean. Registers 3 and 4 contain 1 and 2. -/

namespace LinftySVP.Layered.Main.Impl.Prime
open Algorithm Structured Model Kit

def splitInit : Ops := [.sub 22 20 3, .const 23 0, .emod 26 22 4, .sub 26 3 26]
def splitBody : Ops := [.ediv 22 22 4, .add 23 23 3, .emod 26 22 4, .sub 26 3 26]
def splitCode : Text := .seq (block splitInit) (.whilePos 26 (block splitBody))

def powInit : Ops := [.const 24 0, .add 24 24 21, .const 25 1]
def powBody : Ops := [.emod 26 22 4, .sub 28 3 26, .mul 26 26 24, .add 26 26 28,
  .mul 25 25 26, .emod 25 25 20, .mul 24 24 24, .emod 24 24 20, .ediv 22 22 4]
def powCode : Text := .seq (block powInit) (.whilePos 22 (block powBody))

/-- For 0 ≤ x < p, the quotient 1/(p-x) detects -1. The first flag detects
x = 1 using 1/(1+(x-1)^2), which also treats x = 0 correctly. -/
def chainInit : Ops := [.sub 26 25 3, .mul 26 26 26, .add 26 26 3, .ediv 27 3 26]
def chainBody : Ops := [.sub 26 20 25, .ediv 26 3 26, .sub 28 3 27, .mul 26 26 28,
  .add 27 27 26, .mul 25 25 25, .emod 25 25 20, .sub 23 23 3]
def chainCode : Text := .seq (block chainInit) (.whilePos 23 (block chainBody))

def strongCode : Text := .seq splitCode (.seq powCode chainCode)

/-- All intermediates read by the three loops fit in the width of p squared. -/
structure ResidueSpace (w : Window) (p : ℕ) : Prop where
  bank : ctl < w.hi
  large : 1 < p
  product : bits ((p*p : ℕ) : ℤ) ≤ (w.env 0).width

private theorem ResidueSpace.word {w p} (sp : ResidueSpace w p) (v : ℕ) (h : v ≤ p*p) :
    bits (v : ℤ) ≤ (w.env 0).width := (cast_bits_le h).trans sp.product
private theorem ResidueSpace.residue {w p} (sp : ResidueSpace w p) (v : ℕ) (h : v ≤ p) :
    bits (v : ℤ) ≤ (w.env 0).width := sp.word v (h.trans (Nat.le_mul_of_pos_right _ (by have := sp.large; omega)))

def powCells : Finset ℕ := {22,24,25,26,28,256}
private def splitCells : Finset ℕ := {22,23,26,256}
private def chainCells : Finset ℕ := {23,25,26,27,28,256}
def strongCells : Finset ℕ := {22,23,24,25,26,27,28,256}

private structure Constants (p : ℕ) (m : Memory) : Prop where
  one : m 3 = 1
  two : m 4 = 2
  modulus : m 20 = p

private theorem Constants.keep {p m u} (c : Constants p m) (same : SameOutside strongCells m u) :
    Constants p u :=
  ⟨(same 3 (by decide)).trans c.one, (same 4 (by decide)).trans c.two,
    (same 20 (by decide)).trans c.modulus⟩

private theorem pow_subset : powCells ⊆ strongCells := by decide
private theorem split_subset : splitCells ⊆ strongCells := by decide
private theorem chain_subset : chainCells ⊆ strongCells := by decide

local macro "eval_regs" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) [evalBlock, safeBlock, safeOp, Named.Op.lower,
    bank, Op.instruction, Op.eval, memoryAddresses, operands, Finsupp.update_apply, *] <;>
  (repeat' apply And.intro) <;> first | assumption | exact True.intro | omega | skip)
local macro "block_writes" : tactic => `(tactic|
  simp [writesIn, Op.writeAddress, Named.Op.lower, bank, powInit, powBody, splitInit, splitBody,
    chainInit, chainBody, powCells, splitCells, chainCells])
local macro "ctrl" : tactic => `(tactic| simp [show ctl = 256 from rfl, Finsupp.update_apply])

private theorem pow_step {w p} (sp : ResidueSpace w p) (m : Memory) (c : Constants p m)
    (e b acc : ℕ) (ew : e ≤ p) (bw : b < p) (aw : acc < p)
    (he : m 22 = e) (hb : m 24 = b) (ha : m 25 = acc) :
    let u := evalBlock powBody m
    Steps w (block powBody) m u 9 ∧ SameOutside powCells m u ∧
    u 22 = ((e/2 : ℕ) : ℤ) ∧ u 24 = ((b*b % p : ℕ) : ℤ) ∧
    u 25 = ((if e%2 = 0 then acc else acc*b % p : ℕ) : ℤ) := by
  obtain ⟨one,two,modulus⟩ := c
  have bankRoom : 256 < w.hi := sp.bank
  have pos := sp.large
  have wp := sp.residue p le_rfl
  have we := sp.residue e ew
  have wb := sp.residue b bw.le
  have wa := sp.residue acc aw.le
  have w1 := sp.residue 1 (by omega)
  have w2 := sp.residue 2 (by omega)
  have w0 := sp.residue 0 (by omega)
  have wab : bits ((acc : ℤ)*b) ≤ (w.env 0).width :=
    sp.word (acc*b) (Nat.mul_le_mul aw.le bw.le)
  have wbb : bits ((b : ℤ)*b) ≤ (w.env 0).width :=
    sp.word (b*b) (Nat.mul_le_mul bw.le bw.le)
  have modAcc : (acc : ℤ) % (p : ℤ) = acc := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast aw)
  rcases (show e%2 = 0 ∨ e%2 = 1 by omega) with parity|parity <;>
    have digit : (e : ℤ)%2 = _ := congrArg (fun i : ℕ => (i : ℤ)) parity <;>
    refine ⟨Steps.block _ ?_, evalBlock_frame (ops := powBody) (by block_writes),?_,?_,?_⟩ <;>
    unfold powBody <;> eval_regs

private theorem half_size {v : ℕ} (h : 0 < v) : (v/2).size+1 = v.size := by
  have l := congrArg List.length (Preprocessing.NatEncoding.bits_cons v h)
  simpa only [List.length_cons,Nat.size_eq_bits_len] using l.symm

theorem pow_path {w p} (sp : ResidueSpace w p) (e b acc : ℕ) (m : Memory)
    (one : m 3 = 1) (two : m 4 = 2) (modulus : m 20 = p)
    (ew : e ≤ p) (bw : b < p) (aw : acc < p)
    (he : m 22 = e) (hb : m 24 = b) (ha : m 25 = acc) :
    ∃ u, Steps w (.whilePos 22 (block powBody)) m u (12*e.size+3) ∧
      SameOutside powCells m u ∧ u 25 = (powLoop p e b acc : ℕ) := by
  have literals : Constants p m := ⟨one,two,modulus⟩
  clear one two modulus
  induction e using Nat.strong_induction_on generalizing m b acc with
  | h e ih =>
    have word : bits (m 22) ≤ (w.env 0).width := he ▸ sp.residue e ew
    by_cases zero : e = 0
    · subst e
      have trace := Steps.whileDone (r := (22 : Fin 256)) (body := block powBody)
        (m := m) (by change ¬0 < m 22; omega) sp.bank word
      refine ⟨_,by simpa using trace,(SameOutside.refl powCells m).update (by decide) 1,?_⟩
      simpa [powLoop, show ctl = 256 from rfl, Finsupp.update_apply] using ha
    · have small : e/2 < e := by omega
      have pass := pow_step sp m literals e b acc ew bw aw he hb ha
      let u := (evalBlock powBody m).update ctl 1
      have keep : SameOutside powCells m u := pass.2.1.update (by decide) 1
      have c := literals.keep (keep.mono pow_subset)
      have accLt : (if e%2 = 0 then acc else acc*b % p) < p := by
        split <;> first | exact aw | exact Nat.mod_lt _ (by have := sp.large; omega)
      obtain ⟨v,rest,frame,out⟩ := ih (e/2) small (b*b%p) _ u (small.le.trans ew)
        (Nat.mod_lt _ (by have := sp.large; omega)) accLt (by apply Eq.trans _ pass.2.2.1; dsimp [u]; ctrl)
        (by apply Eq.trans _ pass.2.2.2.1; dsimp [u]; ctrl) (by apply Eq.trans _ pass.2.2.2.2; dsimp [u]; ctrl) c
      have trace := Steps.whileMore (r := (22 : Fin 256)) (m := m) (by change 0 < m 22; omega)
        sp.bank word pass.1 rest
      refine ⟨v,?_,keep.trans frame,by rw [powLoop,ite_eq_right zero]; exact out⟩
      convert trace using 1
      have := half_size (v := e) (by omega)
      omega

private theorem split_path {w p} (sp : ResidueSpace w p) (v j : ℕ) (m : Memory)
    (c : Constants p m) (pos : 0 < v) (bound : j+v ≤ p)
    (value : m 22 = v) (count : m 23 = j) (guard : m 26 = 1 - (v : ℤ)%2) :
    ∃ u, Steps w (.whilePos 26 (block splitBody)) m u (7*(splitTwos v).1+3) ∧
      SameOutside splitCells m u ∧ u 22 = ((splitTwos v).2 : ℕ) ∧
      u 23 = ((j+(splitTwos v).1 : ℕ) : ℤ) := by
  have bankRoom : 256 < w.hi := sp.bank
  have large := sp.large
  have w1 := sp.residue 1 (by omega)
  have w2 := sp.residue 2 (by omega)
  have w0 := sp.residue 0 (by omega)
  induction v using Nat.strong_induction_on generalizing m j with
  | h v ih =>
    rcases (show v%2 = 0 ∨ v%2 = 1 by omega) with even|odd
    · let t := v/2
      have ht : t < v := by dsimp [t]; omega
      have parity : (v : ℤ)%2 = 0 := congrArg (fun i : ℕ => (i : ℤ)) even
      have g : m 26 = 1 := by simp [guard,parity]
      have val : splitTwos v = ((splitTwos t).1+1,(splitTwos t).2) := by
        rw [splitTwos, dite_eq_left ⟨pos,even⟩]
      have wv := sp.residue v (by omega)
      have wj := sp.residue j (by omega)
      have wt : bits ((v : ℤ)/2) ≤ (w.env 0).width := sp.residue t (by omega)
      have mod2 : 0 ≤ ((v : ℤ)/2)%2 ∧ ((v : ℤ)/2)%2 < 2 := by omega
      have wd : bits (((v : ℤ)/2)%2) ≤ (w.env 0).width := by
        rcases (show ((v : ℤ)/2)%2 = 0 ∨ ((v : ℤ)/2)%2 = 1 by omega) with eq|eq <;> rw [eq] <;> assumption
      have one := c.one; have two := c.two
      have trace := Steps.block (w := w) (m := m) splitBody (by unfold splitBody; eval_regs)
      let u := (evalBlock splitBody m).update ctl 1
      have keep : SameOutside splitCells m u :=
        (evalBlock_frame (ops := splitBody) (by block_writes)).update (by decide) 1
      have cv : u 22 = (t : ℤ) := by dsimp [u,t,splitBody]; ctrl; eval_regs
      have cj : u 23 = ((j+1 : ℕ) : ℤ) := by dsimp [u,splitBody]; ctrl; eval_regs
      have cg : u 26 = 1-(t : ℤ)%2 := by dsimp [u,t,splitBody]; ctrl; eval_regs
      obtain ⟨z,rest,frame,rv,rj⟩ := ih t ht (j+1) u (c.keep (keep.mono split_subset))
        (by (dsimp [t]; omega)) (by omega) cv cj cg
      have all := Steps.whileMore (r := (26 : Fin 256)) (m := m) (by change 0 < m 26; omega)
        sp.bank (g ▸ w1) trace rest
      rw [val]
      refine ⟨z,?_,keep.trans frame,rv,?_⟩
      · convert all using 1; simp [splitBody]; omega
      · push_cast at rj ⊢; omega
    · have g : m 26 = 0 := by have : (v : ℤ)%2 = 1 := congrArg (fun i : ℕ => (i : ℤ)) odd; omega
      have val : splitTwos v = (0,v) := by rw [splitTwos,dite_eq_right (by omega)]
      rw [val]
      refine ⟨_,Steps.whileDone (r := (26 : Fin 256)) (m := m) (by change ¬0 < m 26; omega)
        sp.bank (g ▸ w0),(SameOutside.refl splitCells m).update (by decide) 1,?_,?_⟩
      · simpa [show ctl = 256 from rfl, Finsupp.update_apply] using value
      · simpa [show ctl = 256 from rfl, Finsupp.update_apply] using count

private theorem split_exec {w p} (sp : ResidueSpace w p) (m : Memory) (c : Constants p m) :
    ∃ u, Steps w splitCode m u (4+(7*(splitTwos (p-1)).1+3)) ∧
      SameOutside splitCells m u ∧ u 22 = ((splitTwos (p-1)).2 : ℕ) ∧
      u 23 = ((splitTwos (p-1)).1 : ℕ) := by
  obtain ⟨one,two,modulus⟩ := c
  have large := sp.large
  have room : 256 < w.hi := sp.bank
  have wp := sp.residue p le_rfl
  have w0 := sp.residue 0 (by omega)
  have w1 := sp.residue 1 (by omega)
  have w2 := sp.residue 2 (by omega)
  have toInt : ((p-1 : ℕ) : ℤ) = (p : ℤ)-1 := by omega
  have wd : bits ((p : ℤ)-1) ≤ (w.env 0).width := toInt ▸ sp.residue (p-1) (by omega)
  have wb : bits (((p : ℤ)-1)%2) ≤ (w.env 0).width := by
    rcases (show ((p : ℤ)-1)%2 = 0 ∨ ((p : ℤ)-1)%2 = 1 by omega) with eq|eq <;> rw [eq] <;> assumption
  let u := evalBlock splitInit m
  have step := Steps.block (w := w) (m := m) splitInit (by unfold splitInit; eval_regs)
  have keep : SameOutside splitCells m u := evalBlock_frame (ops := splitInit) (by block_writes)
  obtain ⟨z,rest,hf,hv,hj⟩ := split_path sp (p-1) 0 u ((Constants.mk one two modulus).keep (keep.mono split_subset))
    (by omega) (by omega) (by dsimp [u,splitInit]; eval_regs)
    (by dsimp [u,splitInit]; eval_regs) (by dsimp [u,splitInit]; eval_regs)
  exact ⟨z,step.seq rest,keep.trans hf,hv,by simpa using hj⟩

private theorem pow_exec {w p} (sp : ResidueSpace w p) (m : Memory) (c : Constants p m)
    {e a : ℕ} (he : m 22 = e) (ha : m 21 = a) (ew : e ≤ p) (aw : a < p) :
    ∃ u, Steps w powCode m u (3+(12*e.size+3)) ∧ SameOutside powCells m u ∧
      u 25 = (powLoop p e a 1 : ℕ) := by
  have room : 256 < w.hi := sp.bank
  have w0 := sp.residue 0 (by omega)
  have w1 := sp.residue 1 (by omega)
  have wa := sp.residue a aw.le
  let u := evalBlock powInit m
  have step := Steps.block (w := w) (m := m) powInit (by unfold powInit; eval_regs)
  have keep : SameOutside powCells m u := evalBlock_frame (ops := powInit) (by block_writes)
  have d := c.keep (keep.mono pow_subset)
  obtain ⟨v,rest,frame,out⟩ := pow_path sp e a 1 u d.one d.two d.modulus ew aw sp.large
    (by dsimp [u,powInit]; eval_regs) (by dsimp [u,powInit]; eval_regs) (by dsimp [u,powInit]; eval_regs)
  exact ⟨v,step.seq rest,keep.trans frame,out⟩

def flag (b : Bool) : ℤ := if b then 1 else 0

private theorem chain_path {w p} (sp : ResidueSpace w p) (s x : ℕ) (b : Bool) (m : Memory)
    (c : Constants p m) (sc : s ≤ p) (xc : x < p)
    (count : m 23 = s) (value : m 25 = x) (passed : m 27 = flag b) :
    ∃ u, Steps w (.whilePos 23 (block chainBody)) m u (11*s+3) ∧
      SameOutside chainCells m u ∧ u 27 = flag (b || minusChain p x s) := by
  have room : 256 < w.hi := sp.bank
  have large := sp.large
  have w0 := sp.residue 0 (by omega)
  have w1 := sp.residue 1 (by omega)
  have wp := sp.residue p le_rfl
  induction s generalizing m x b with
  | zero =>
    have trace := Steps.whileDone (r := (23 : Fin 256)) (m := m) (body := block chainBody)
      (by change ¬0 < m 23; omega) sp.bank (count ▸ w0)
    exact ⟨_,by simpa using trace,(SameOutside.refl chainCells m).update (by decide) 1,
      by simpa [minusChain,show ctl = 256 from rfl,Finsupp.update_apply] using passed⟩
  | succ s ih =>
    have bit : (1 : ℤ)/((p : ℤ)-x) = flag (decide (x = p-1)) := by
      by_cases hx : x = p-1
      · simp [flag,hx,show (p : ℤ)-(↑(p-1 : ℕ) : ℤ) = 1 by omega]
      · simp only [flag,hx,decide_false, Bool.false_eq_true, ite_false]
        apply Int.ediv_eq_zero_of_lt <;> omega
    have ws := sp.residue (s+1) sc
    have wx := sp.residue x xc.le
    have wxx : bits ((x : ℤ)*x) ≤ (w.env 0).width := sp.word (x*x) (Nat.mul_le_mul xc.le xc.le)
    have wd : bits ((p : ℤ)-x) ≤ (w.env 0).width := by
      rw [← Nat.cast_sub xc.le]; exact sp.residue _ (Nat.sub_le ..)
    have one := c.one; have modulus := c.modulus
    let u := (evalBlock chainBody m).update ctl 1
    have keep : SameOutside chainCells m u :=
      (evalBlock_frame (ops := chainBody) (by block_writes)).update (by decide) 1
    have ws' : bits ((s : ℤ)+1) ≤ (w.env 0).width := ws
    have known : safeBlock w chainBody m ∧ u 23 = (s : ℤ) ∧
        u 25 = ((x*x%p : ℕ) : ℤ) ∧ u 27 = flag (b || decide (x=p-1)) := by
      have control : ctl = 256 := rfl
      cases hit : decide (x=p-1) <;> cases b <;> simp [hit,flag] at bit passed ⊢ <;>
        dsimp [u,chainBody] <;> eval_regs
    obtain ⟨v,rest,frame,out⟩ := ih (x*x%p) (b || decide (x=p-1)) u (c.keep (keep.mono chain_subset))
      (by omega) (Nat.mod_lt _ (by omega)) known.2.1 known.2.2.1 known.2.2.2
    have trace := Steps.whileMore (r := (23 : Fin 256)) (m := m) (by change 0 < m 23; omega) sp.bank
      (count ▸ ws) (Steps.block chainBody known.1) rest
    refine ⟨v,?_,keep.trans frame,by simpa only [minusChain,Bool.or_assoc] using out⟩
    convert trace using 1; simp [chainBody]; omega

private theorem chain_exec {w p} (sp : ResidueSpace w p) (s x : ℕ) (m : Memory)
    (c : Constants p m) (sc : s ≤ p) (xc : x < p) (count : m 23 = s) (value : m 25 = x) :
    ∃ u, Steps w chainCode m u (4+(11*s+3)) ∧ SameOutside chainCells m u ∧
      u 27 = flag (decide (x = 1) || minusChain p x s) := by
  have large := sp.large
  have room : 256 < w.hi := sp.bank
  have one := c.one
  have w1 := sp.residue 1 (by omega)
  have w2 := sp.residue 2 (by omega)
  have wx := sp.residue x xc.le
  have bounded (z : ℤ) (h : z.natAbs ≤ p*p) : bits z ≤ (w.env 0).width :=
    sp.word z.natAbs h
  have small : ((x : ℤ)-1).natAbs < p := by omega
  have square : ((x : ℤ)-1).natAbs*((x : ℤ)-1).natAbs < p*p :=
    Nat.mul_lt_mul_of_lt_of_le small small.le (by omega)
  have wd : bits ((x : ℤ)-1) ≤ (w.env 0).width := by
    apply bounded; exact small.le.trans (Nat.le_mul_of_pos_right _ (by omega))
  have wdd : bits (((x : ℤ)-1)*((x : ℤ)-1)) ≤ (w.env 0).width := bounded _ (by rw [Int.natAbs_mul]; exact square.le)
  have wdd' : bits (((x : ℤ)-1)*((x : ℤ)-1)+1) ≤ (w.env 0).width := by
    apply bounded
    exact (Int.natAbs_add_le ..).trans (by rw [Int.natAbs_mul,Int.natAbs_one]; omega)
  have bit : (1 : ℤ)/(((x : ℤ)-1)*((x : ℤ)-1)+1) = flag (decide (x=1)) := by
    by_cases hx : x = 1
    · simp [hx,flag]
    · have nz : (x : ℤ)-1 ≠ 0 := by omega
      have pos : 0 < ((x : ℤ)-1)*((x : ℤ)-1) := by simpa only [sq] using sq_pos_of_ne_zero nz
      simp only [hx,flag,decide_false,Bool.false_eq_true,ite_false]
      apply Int.ediv_eq_zero_of_lt <;> omega
  let u := evalBlock chainInit m
  have keep : SameOutside chainCells m u := evalBlock_frame (ops := chainInit) (by block_writes)
  have step := Steps.block (w := w) (m := m) chainInit (by unfold chainInit; eval_regs)
  obtain ⟨v,rest,frame,out⟩ := chain_path sp s x (decide (x=1)) u (c.keep (keep.mono chain_subset)) sc xc
    (by dsimp [u,chainInit]; eval_regs) (by dsimp [u,chainInit]; eval_regs) (by dsimp [u,chainInit]; eval_regs)
  exact ⟨v,step.seq rest,keep.trans frame,out⟩

/-- Instruction count of the base test. The same count bounds the prefix
and time in any caller placement through Kit.Steps. -/
def strongSteps (p : ℕ) : ℕ :=
  let sd := splitTwos (p-1)
  (4+(7*sd.1+3))+((3+(12*sd.2.size+3))+(4+(11*sd.1+3)))

theorem strong_path {w p} (sp : ResidueSpace w p) (a : ℕ) (m : Memory)
    (aw : a < p) (one : m 3 = 1) (two : m 4 = 2) (modulus : m 20 = p) (base : m 21 = a) :
    ∃ u, Steps w strongCode m u (strongSteps p) ∧ SameOutside strongCells m u ∧
      u 27 = flag (strongBase p a) := by
  have c : Constants p m := ⟨one,two,modulus⟩
  have pos : 0 < p-1 := by have := sp.large; omega
  let sd := splitTwos (p-1)
  have hs : sd.1 < (p-1).size := by
    rw [Nat.lt_size]
    dsimp [sd]; rw [splitTwos_spec pos]; exact Nat.le_of_dvd pos (Nat.ordProj_dvd (p-1) 2)
  have sc : sd.1 ≤ p := by
    have us := (Nat.size_le.mpr (Nat.lt_two_pow_self (n := p-1))); omega
  have dc : sd.2 ≤ p := by
    dsimp [sd]; rw [splitTwos_spec pos]; exact (Nat.div_le_self ..).trans (Nat.sub_le ..)
  obtain ⟨u,h₀,keep₀,d,count⟩ := split_exec sp m c
  have cu := c.keep (keep₀.mono split_subset)
  obtain ⟨v,h₁,keep₁,x⟩ := pow_exec sp u cu d ((keep₀ 21 (by decide)).trans base) dc aw
  have cv := cu.keep (keep₁.mono pow_subset)
  obtain ⟨z,h₂,keep₂,result⟩ := chain_exec sp sd.1 (powLoop p sd.2 a 1) v cv sc
    (powLoop_lt (by have := sp.large; omega) sp.large) ((keep₁ 23 (by decide)).trans count) x
  refine ⟨z,h₀.seq (h₁.seq h₂),((keep₀.mono split_subset).trans (keep₁.mono pow_subset)).trans
    (keep₂.mono chain_subset),?_⟩
  rw [← strong_eq sp.large a]
  exact result

end LinftySVP.Layered.Main.Impl.Prime
