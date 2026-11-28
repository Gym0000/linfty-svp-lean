import LinftySVP.Layered.Lib.Arrays
import LinftySVP.Layered.Lib.Regs
import LinftySVP.Layered.Lib.Blocks
import LinftySVP.Layered.Lib.Refine
import LinftySVP.Layered.Pilot.RejectModel

/-! Fixed, relocatable HNF coordinate draw. The register bank is restored on return.
One flat loop alternates digit accumulation and a completed rejection trial. -/

noncomputable section
namespace LinftySVP.Layered.Pilot.CoordinateDraw
open Algorithm Structured Constructors.Resources

inductive Port | modulus | width | attempts | output deriving DecidableEq
inductive Reg
  | pm | pw | pr | po | modulus | width | trials | left | candidate | weight | result | one
  | digit | edge | keep | tmp
  deriving DecidableEq
open Reg

def bank : Named.Allocation Reg where
  count := 16
  index := ⟨fun r => ⟨r.ctorIdx, by cases r <;> decide⟩, by
    intro a b h
    have eqn := congrArg Fin.val h
    cases a <;> cases b <;> first | rfl | contradiction⟩

structure Placement where
  base : ℕ
  ptr : Port → ℕ
  old : ℤ

structure Params extends Placement where
  m : ℕ
  r : ℕ
  positive : 0 < m

namespace Params
abbrev k (c : Params) := Nat.clog 2 c.m
abbrev addr (c : Params) := bank.address c.base
abbrev ctl (c : Params) := bank.limit c.base
def top (c : Params) := 1 + max c.ctl (max (c.ptr .modulus) (max (c.ptr .width)
  (max (c.ptr .attempts) (c.ptr .output))))
def cap (c : Params) := c.top + c.m + c.r + c.k + 4 * 2^c.k + 8
def W (c : Params) := addressBits c.cap
def A (c : Params) (L : ℕ) := addressBits (max c.top L)
def unit (c : Params) (L : ℕ) := price (c.A L) c.W
def env (c : Params) : Envelope := ⟨c.top,c.W⟩

theorem ctl_lt (c : Params) : c.ctl < c.top := by unfold top; omega
theorem reg_lt (c : Params) (i : Reg) : c.addr i < c.top :=
  (bank.address_bounds c.base i).2.trans c.ctl_lt
theorem ptr_lt (c : Params) (p : Port) : c.ptr p < c.top := by cases p <;> simp [top] <;> omega
theorem word {c : Params} {n : ℕ} (h : n ≤ c.cap) : bits (n : ℤ) ≤ c.W := cast_bits_le h

theorem ptr_width (c : Params) (p : Port) : addressBits (c.ptr p) ≤ c.W :=
  word (by have := c.ptr_lt p; unfold cap; omega)

def cell (c : Params) (out : ℤ) : Port → ℤ
  | .modulus => c.m | .width => c.k | .attempts => c.r | .output => out

def cells (c : Params) (out : ℤ) : HProp :=
  (c.ptr .modulus ↦ₕ (c.m : ℤ)) ∗ (c.ptr .width ↦ₕ (c.k : ℤ)) ∗
    (c.ptr .attempts ↦ₕ (c.r : ℤ)) ∗ (c.ptr .output ↦ₕ out)
end Params

abbrev Image := BlockState Reg ℤ
abbrev Image.out (i : Image) := i.data
abbrev Action := BlockAction Reg Port Unit

def owned (c : Params) (i : Image) := Regs bank c.base i.regs ∗ c.cells i.out

private theorem reg_read {c : Params} {i : Image} {mem} (h : holds (owned c i) mem) (d : Reg) :
    mem (c.addr d) = i.regs d := regs_read (holds_left h) d (by simp)

private theorem data_read {c : Params} {out : ℤ} {mem} (hs : holds (c.cells out) mem) (p : Port) :
    mem (c.ptr p) = c.cell out p := by
  cases p
  · exact point_value (holds_left hs)
  · exact point_value (holds_left (holds_right hs))
  · exact point_value (holds_left (holds_right (holds_right hs)))
  · exact point_value (holds_right (holds_right (holds_right hs)))

private theorem output_write {c : Params} {old : ℤ} {mem F} (h : holds (c.cells old ∗ F) mem)
    (z : ℤ) : holds (c.cells z ∗ F) (mem.update (c.ptr .output) z) := by
  let rest := (c.ptr .modulus ↦ₕ (c.m : ℤ)) ∗ (c.ptr .width ↦ₕ (c.k : ℤ)) ∗
    (c.ptr .attempts ↦ₕ (c.r : ℤ)) ∗ F
  have hs : holds ((c.ptr .output ↦ₕ old) ∗ rest) mem := by
    simpa only [Params.cells,rest,sep_assoc,sep_left_comm,sep_comm] using h
  simpa only [Params.cells,rest,sep_assoc,sep_left_comm,sep_comm] using write_point hs z

private def blockMemory (c : Params) : BlockMemory ℤ Port Unit where
  owns := c.cells
  readAddr := c.ptr
  writeAddr := fun _ => c.ptr .output
  read := c.cell
  write := fun _ _ z => z
  read_spec := fun _ p _ h => data_read h p
  write_spec := fun _ _ z _ _ h => output_write h z

private theorem checked_block (c : Params) (L : ℕ) (ops : List Action) {i j : Image}
    (ok : BlockAction.checked (blockMemory c) c.env j ops i) :
    Triple (blockCert bank c.base (ops.map BlockAction.named)).val (owned c i) (owned c j)
      (c.unit L * ops.length) L c.env :=
  BlockAction.block_spec bank c.base (c.A L) L (blockMemory c) c.env c.ctl_lt.le
    (address_bound c.top L) ops ok

private def otherCells (c : Params) (i : Image) (d : Reg) : HProp :=
  RegsExcept bank c.base {c.addr d} i.regs ∗ c.cells i.data

private theorem split_reg (c : Params) (i : Image) (d : Reg) :
    owned c i = (c.addr d ↦ₕ i.regs d) ∗ otherCells c i d := by
  rw [owned,regs_split bank c.base i.regs d,sep_assoc,otherCells]

private theorem split_written (c : Params) (i : Image) (d : Reg) (z : ℤ) :
    owned c (i.setReg d z) = (c.addr d ↦ₕ z) ∗ otherCells c i d := by
  rw [owned,Regs,BlockState.setReg,regs_extract_written bank c.base ∅ i.regs d z (by simp),
    sep_assoc,otherCells]
  rfl

def setup : List Action :=
  [.load modulus pm .modulus, .load width pw .width, .load trials pr .attempts,
   .arith .add left width left, .lit weight 1, .lit one 1]

/-- edge = 1 at a trial boundary. A completed candidate is accepted exactly
when 1 / (candidate / modulus + 1) is one. The unused boundary bit is discarded. -/
def digits : List Action :=
  [.arith .add edge left one, .arith .ediv edge one edge, .arith .sub keep one edge,
   .arith .ediv tmp candidate modulus, .arith .add tmp tmp one, .arith .ediv tmp one tmp,
   .arith .mul tmp tmp edge, .arith .add result candidate one, .arith .mul result result tmp,
   .arith .sub trials trials edge, .arith .sub tmp one tmp, .arith .mul trials trials tmp,
   .arith .mul digit digit weight, .arith .add candidate candidate digit, .arith .mul candidate candidate keep,
   .arith .add weight weight weight, .arith .mul weight weight keep, .arith .add weight weight edge,
   .arith .sub left left keep, .arith .mul tmp edge width, .arith .add left left tmp,
   .lit digit 0, .lit tmp 0, .lit edge 0, .lit keep 0]

def receive : List Action :=
  [.store po result (), .lit modulus 0, .lit width 0, .lit trials 0, .lit left 0,
   .lit candidate 0, .lit weight 0, .lit result 0, .lit one 0]

def source : LoopBlock Reg where
  before := setup.map BlockAction.named
  guard := trials
  body := .fairBit digit :: digits.map BlockAction.named
  after := receive.map BlockAction.named

def initialRegs (c : Params) : Reg → ℤ
  | pm => c.ptr .modulus | pw => c.ptr .width | pr => c.ptr .attempts | po => c.ptr .output
  | _ => 0

def liveImage (c : Params) (x : Cursor) : Image :=
  ⟨fun i => match i with
    | .modulus => c.m | .width => c.k | .trials => x.trials | .left => x.left | .candidate => x.candidate
    | .weight => x.weight | .result => x.output | .one => 1 | _ => initialRegs c i, c.old⟩

def pre (c : Params) (input : ℕ × ℕ) : HProp := fun h =>
  input = (c.m,c.r) ∧ owned c ⟨initialRegs c,c.old⟩ h

def post (c : Params) (z : ℤ) := owned c ⟨initialRegs c,z⟩
def decode (c : Params) (m : Memory) := m (c.ptr .output)

def Good (c : Params) (x : Cursor) : Prop :=
  x.trials ≤ c.r ∧ x.left ≤ c.k ∧ x.candidate < x.weight ∧
    x.weight = 2^(c.k-x.left) ∧ x.output ≤ c.m

def rep (c : Params) (x : Cursor) : HProp := fun h => Good c x ∧ owned c (liveImage c x) h
def readCursor (c : Params) (mem : Memory) : Cursor :=
  ⟨(mem (c.addr trials)).toNat,(mem (c.addr left)).toNat,(mem (c.addr candidate)).toNat,
    (mem (c.addr weight)).toNat,(mem (c.addr result)).toNat⟩
def counter (c : Params) : CountInvariant Cursor :=
  ⟨rep c, readCursor c, Cursor.active c.k c.r, fun x => min (x.remaining c.k) (rounds c.m c.r)⟩

theorem start_good (c : Params) : Good c (Cursor.start c.k c.r) := by simp [Good,Cursor.start]
theorem advance_good (c : Params) (x : Cursor) (h : Good c x) (b : Bool) :
    Good c (x.advance c.m c.k b) := by
  obtain ⟨ht,hj,hv,hw,ho⟩ := h
  unfold Cursor.advance
  split
  · split
    · simp [Good]; omega
    · simp [Good,Cursor.start]; omega
  · rename_i pos
    have exp : c.k-(x.left-1) = (c.k-x.left)+1 := by omega
    have power : 2*x.weight = 2^(c.k-(x.left-1)) := by rw [hw,exp,pow_succ,Nat.mul_comm]
    refine ⟨ht,(Nat.sub_le ..).trans hj,?_,power,Nat.zero_le _⟩
    cases b <;> simp [RuntimeRandom.digitValue] <;> omega

private theorem heap_reg {c : Params} {i : Image} {h} (hi : owned c i h) (d : Reg) :
    h (c.addr d) = some (i.regs d) := sep_get_left hi (fun _ h => h.2 d (by simp))

theorem counter_valid (c : Params) : (counter c).Valid c.ctl (c.addr trials) (rounds c.m c.r) := by
  refine ⟨?_,?_,?_,fun _ => min_le_right ..,?_⟩
  · intro x mem hx
    have hi := holds_mono (P := rep c x) (fun _ h => h.2) hx
    change readCursor c mem = x
    cases x
    simp [readCursor,reg_read hi,liveImage]
  · intro x h hx
    obtain ⟨ht,hj,_,_,_⟩ := hx.1
    exact ⟨_,heap_reg hx.2 trials,by simp [counter,liveImage,Cursor.active,ht,hj]⟩
  · intro x h hx
    obtain ⟨own,write⟩ := transfer_frame (F := c.cells c.old) (regs_transfer bank c.base ∅ (liveImage c x).regs) h hx.2
    exact ⟨own,hx.1,write⟩
  · intro x hx
    obtain ⟨ht,hr,hj⟩ := of_decide_eq_true hx
    change 0 < min (x.remaining c.k) (c.r*(c.k+1))
    rw [min_eq_left (Cursor.remaining_le c.k c.r x hr hj)]
    simp [Cursor.remaining,show x.trials ≠ 0 by omega]

theorem branch_price (c : Params) (L : ℕ) (x : Cursor) :
    BranchPrice (rep c x) c.ctl (c.addr trials) L (c.A L) c.W c.env := by
  apply branch_price_reg (e := c.env) bank c.base trials L (fun _ _ => c.ctl_lt) ?_
    (Params.word (c := c) (n := 1) (by unfold Params.cap; omega))
  intro h hx
  exact ⟨_,heap_reg hx.2 trials,Params.word (by have := hx.1.1; unfold Params.cap; omega)⟩

theorem post_decode (c : Params) (z mem) (h : holds (post c z) mem) : decode c mem = z :=
  data_read (holds_right h) .output

local macro "word_bound" : tactic => `(tactic| first
  | assumption | rfl | omega
  | (apply Nat.size_le_size; unfold Params.cap; omega)
  | (apply nonneg_bits_le <;> first | omega | (unfold Params.cap; push_cast; omega))
  | (change addressBits 1 ≤ _; apply Nat.size_le_size; unfold Params.cap; omega))

private theorem setup_spec (c : Params) (L : ℕ) :
    Triple (source.headCall bank c.base) (owned c ⟨initialRegs c,c.old⟩)
      (owned c (liveImage c (Cursor.start c.k c.r))) (c.unit L * setup.length) L c.env := by
  apply checked_block c L setup
  simp [setup,BlockAction.checked,BlockAction.safe,BlockAction.update,Refines.Arithmetic.eval,BlockState.setReg,
    initialRegs,blockMemory,Params.env,Params.cell,liveImage,Cursor.start,c.ptr_lt,c.ptr_width,Function.update_apply]
  repeat' apply And.intro
  all_goals first | word_bound | (intro d; cases d <;> rfl)

private theorem receive_spec (c : Params) (L : ℕ) (x : Cursor) (hx : Good c x) :
    Triple (source.tailCall bank c.base) (owned c (liveImage c x)) (post c (x.output : ℤ))
      (c.unit L * receive.length) L c.env := by
  have ho := hx.2.2.2.2
  apply checked_block c L receive
  simp [receive,BlockAction.checked,BlockAction.safe,BlockAction.update,BlockState.setReg,blockMemory,Params.env,c.ptr_lt,c.ptr_width,initialRegs,liveImage,Function.update_apply]
  repeat' apply And.intro
  all_goals first | word_bound | (intro d; cases d <;> rfl)

set_option maxHeartbeats 2400000 in
private theorem digits_spec (c : Params) (L : ℕ) (x : Cursor) (b : Bool)
    (hx : Good c x) (ht : 0 < x.trials) :
    Triple (blockCert bank c.base (digits.map BlockAction.named)).val
      (owned c ((liveImage c x).setReg digit (if b then 1 else 0)))
      (owned c (liveImage c (x.advance c.m c.k b))) (c.unit L * digits.length) L c.env := by
  obtain ⟨hr,hj,hv,hw,ho⟩ := hx
  have wh : x.weight ≤ 2^c.k := by rw [hw]; exact Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have qlo : (0 : ℤ) ≤ (x.candidate : ℤ)/(c.m : ℤ) := Int.ediv_nonneg (by omega) (by omega)
  have qhi := Int.ediv_le_self (c.m : ℤ) (show 0 ≤ (x.candidate : ℤ) by omega)
  have iq : (1 : ℤ)/((x.candidate : ℤ)/(c.m : ℤ)+1) =
      (if x.candidate < c.m then 1 else 0) := int_one_ediv_quot_succ _ _ c.positive
  apply checked_block c L digits
  simp only [digits,BlockAction.checked,BlockAction.safe,BlockAction.update,BlockState.setReg,Refines.Arithmetic.eval,
    liveImage,initialRegs,Params.env,Function.update_apply]
  by_cases hj0 : x.left = 0 <;> by_cases hvm : x.candidate < c.m <;> cases b
  all_goals
    simp [int_one_ediv_succ,iq,hj0,hvm,Cursor.advance,Cursor.start,RuntimeRandom.digitValue,
      (by omega)]
    repeat' apply And.intro
  all_goals first | word_bound | (intro d; cases d <;> simp [*] <;> omega)

private theorem body_refines (c : Params) (L : ℕ) :
    Refines (source.bodyCall bank c.base) (fun x => guarded (rep c x) (c.addr trials) true)
      (rep c) (readCursor c) (Cursor.counted c.m c.k digits.length) (c.unit L) L c.env := by
  apply Refines.per_input (counter_valid c).unique
  rintro x ⟨mem,hm⟩
  let i := liveImage c x
  have hx : Good c x := hm.choose_spec.1.1
  have pos : 0 < x.trials := of_decide_eq_true
    (guarded_get hm.choose_spec (heap_reg hm.choose_spec.1.2 trials))
  refine Refines.coin_then (e := c.env) (U := c.unit L) (k := digits.length)
    (old := i.regs digit) (F := otherCells c i digit) (out := x.advance c.m c.k)
    (Next.toBlock (Returning.atom c.ctl (.fairBit (c.addr digit))) (digits.map BlockAction.named))
    (c.reg_lt digit) (fairBit_le_price ((c.reg_lt digit).trans_le (address_bound c.top L))) ?_ ?_
    (counter_valid c).unique
  · intro h hh
    exact (split_reg c i digit) ▸ hh.1.2
  · intro b
    exact (digits_spec c L x b hx pos).consequence (by rw [split_written]; exact entails_refl)
      (fun _ h => ⟨advance_good c x hx b,h⟩) le_rfl

private theorem stages (c : Params) (L : ℕ) :
    source.Stages bank c.base (rounds c.m c.r) (c.A L) c.W L c.env (pre c) (counter c)
      (post c) (decode c) (fun _ => Comp.pay setup.length (Comp.pure (Cursor.start c.k c.r)))
      (Cursor.counted c.m c.k digits.length) (fun x => Comp.pay receive.length (Comp.pure (x.output : ℤ))) := by
  refine ⟨counter_valid c,branch_price c L,fun _ hg _ hy => Cursor.counted_decreases hg hy,?_,body_refines c L,?_⟩
  · apply Refines.ofTriple _ _ _ (counter_valid c).unique
    intro input
    exact (setup_spec c L).consequence (fun _ h => h.2) (fun _ h => ⟨start_good c,h⟩) le_rfl
  · refine Refines.ofTriple _ _ (fun x => triple_pre ?_) (post_decode c)
    intro h hx
    exact ⟨_,hx.1.2,receive_spec c L x hx.1.1⟩

def execution (c : Params) (L : ℕ) := LoopBlock.exec (stages c L)

theorem refines (c : Params) (L : ℕ) : Refines (execution c L) (pre c) (post c)
    (decode c) model (c.unit L) L c.env := by
  apply (LoopBlock.refines (stages c L)).model_congr
  rintro x m hx
  rw [hx.choose_spec.1]
  rfl

theorem steps_eq (m r : ℕ) : source.steps (rounds m r) = ops m r := by
  change 6+(r*(Nat.clog 2 m+1)*(26+3)+3+9) = 29*r*(Nat.clog 2 m+1)+18
  ring

end LinftySVP.Layered.Pilot.CoordinateDraw
