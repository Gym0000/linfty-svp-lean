import LinftySVP.Layered.Lib.Arrays
import LinftySVP.Layered.Lib.Regs
import LinftySVP.Layered.Lib.Blocks
import LinftySVP.Layered.Lib.Refine
import LinftySVP.Algorithm.StructuredRandom

/-! The conditional law at a partly read coordinate uses the existing little-endian
digit law and the remaining capped rejection trials. -/

noncomputable section
namespace LinftySVP.Layered.Pilot.CoordinateDraw
open Algorithm Structured
open FasterSVP.GDD26 (cappedReject)

def tag {m : ℕ} : Option (Fin m) → ℤ
  | none => 0
  | some i => (i.val : ℤ) + 1

structure Cursor where
  trials : ℕ
  left : ℕ
  candidate : ℕ
  weight : ℕ
  output : ℕ
  deriving DecidableEq

namespace Cursor
def start (k r : ℕ) : Cursor := ⟨r,k,0,1,0⟩
def active (k r : ℕ) (x : Cursor) := decide (0 < x.trials ∧ x.trials ≤ r ∧ x.left ≤ k)
def remaining (k : ℕ) (x : Cursor) :=
  if x.trials = 0 then 0 else (x.trials-1)*(k+1) + x.left+1
def advance (m k : ℕ) (x : Cursor) (b : Bool) : Cursor :=
  if x.left = 0 then
    if x.candidate < m then ⟨0,k,0,1,x.candidate+1⟩ else start k (x.trials-1)
  else ⟨x.trials,x.left-1,x.candidate + RuntimeRandom.digitValue b * x.weight,2*x.weight,0⟩

theorem remaining_le (k r : ℕ) (x : Cursor) (ht : x.trials ≤ r) (hj : x.left ≤ k) :
    x.remaining k ≤ r*(k+1) := by
  rcases x with ⟨t,j,v,w,o⟩
  cases t with
  | zero => simp [remaining]
  | succ t =>
    have h := Nat.mul_le_mul_right (k+1) ht
    simp only [remaining,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one,Nat.succ_mul] at *
    omega

theorem decreases {m k r : ℕ} {x : Cursor} (h : x.active k r = true) (b : Bool) :
    (x.advance m k b).remaining k < x.remaining k := by
  obtain ⟨ht,_,hj⟩ := of_decide_eq_true h
  rcases x with ⟨t,j,v,w,o⟩
  cases t with
  | zero => contradiction
  | succ t =>
    cases j with
    | zero =>
      simp only [advance,ite_true,remaining,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]
      split
      · simp
      · have := remaining_le k t (start k t) le_rfl le_rfl
        exact Nat.lt_succ_of_le (by simpa [remaining,start] using this)
    | succ j => simp [advance,remaining]

theorem advance_bounds {m k r : ℕ} {x : Cursor} (ht : x.trials ≤ r) (hj : x.left ≤ k)
    (b : Bool) : (x.advance m k b).trials ≤ r ∧ (x.advance m k b).left ≤ k := by
  unfold advance
  split
  · split <;> simp [start]; omega
  · exact ⟨ht, (Nat.sub_le _ _).trans hj⟩

def trialTail (m k n v : ℕ) : PMF ℤ :=
  if v < m then PMF.pure ((v : ℤ)+1) else (cappedReject m k n).map tag

theorem trial_start (m k n : ℕ) :
    (RuntimeRandom.drawValue k 0 1).bind (trialTail m k n) = (cappedReject m k (n+1)).map tag := by
  rw [cappedReject,PMF.map_bind,← RuntimeRandom.drawValue_trial,PMF.bind_map]
  congr 1
  funext v
  by_cases h : v < m <;> simp [trialTail,RuntimeRandom.accept,h,tag,PMF.pure_map]

/-- Value of finishing the current bit string, then taking the allowed remaining trials. -/
def future (m k : ℕ) (x : Cursor) : PMF ℤ :=
  match x.trials with
  | 0 => PMF.pure (x.output : ℤ)
  | t+1 => (RuntimeRandom.drawValue x.left x.candidate x.weight).bind (trialTail m k t)

theorem future_start (m k t : ℕ) : future m k (start k t) = (cappedReject m k t).map tag := by
  cases t with
  | zero => simp [future,start,cappedReject,PMF.pure_map,tag]
  | succ t => exact trial_start m k t

theorem future_step {m k r : ℕ} {x : Cursor} (h : x.active k r = true) :
    Algorithm.coin.bind (fun b => future m k (x.advance m k b)) = future m k x := by
  obtain ⟨ht,_,_⟩ := of_decide_eq_true h
  rcases x with ⟨t,j,v,w,o⟩
  cases t with
  | zero => contradiction
  | succ t =>
    cases j with
    | zero =>
      by_cases hv : v < m
      · simp [advance,hv,future,RuntimeRandom.drawValue,trialTail,PMF.bind_const,PMF.pure_bind]
      · simp only [advance,ite_true,ite_eq_right hv,Nat.add_one_sub_one,future_start,PMF.bind_const]
        simp [future,RuntimeRandom.drawValue,trialTail,hv,PMF.pure_bind]
    | succ j => simp [advance,future,RuntimeRandom.drawValue,PMF.bind_bind]

def counted (m k extra : ℕ) (x : Cursor) : Comp Cursor :=
  Comp.coin.bind fun b => Comp.pay extra (Comp.pure (x.advance m k b))

theorem counted_value (m k extra : ℕ) (x : Cursor) :
    (counted m k extra x).value = Algorithm.coin.map (x.advance m k) := by
  simp [counted,Comp.value_bind,PMF.map,Function.comp_def]

theorem counted_decreases {m k r extra : ℕ} {x : Cursor} (h : x.active k r = true)
    {y : Cursor} (hy : y ∈ (counted m k extra x).value.support) :
    min (y.remaining k) (r*(k+1)) < min (x.remaining k) (r*(k+1)) := by
  rw [counted_value] at hy
  obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
  obtain ⟨_,ht,hj⟩ := of_decide_eq_true h
  have := remaining_le k r x ht hj
  have := decreases (m := m) h b
  omega

theorem finish_law (m k r extra fuel : ℕ) (x : Cursor) (ht : x.trials ≤ r) (hj : x.left ≤ k)
    (hf : x.remaining k ≤ fuel) :
    (Comp.loop (active k r) (counted m k extra) 3 3 fuel x).value.map
      (fun y => (y.output : ℤ)) = future m k x := by
  apply Comp.loop_value_map (valid := fun y => y.trials ≤ r ∧ y.left ≤ k)
    (fun y => y.remaining k) (fun y => (y.output : ℤ)) (future m k) ?_ ?_ ?_ 3 3 fuel x ⟨ht,hj⟩ hf
  · intro y hy hg z hz
    rw [counted_value] at hz
    obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    exact ⟨advance_bounds hy.1 hy.2 b, decreases hg b⟩
  · intro y _ hg
    rw [counted_value, PMF.bind_map]
    exact future_step hg
  · intro y hy off
    simp [future,(by (simp [active,hy.1,hy.2] at off; omega))]

theorem counted_ops (m k extra : ℕ) (x : Cursor) : (counted m k extra x).OpsLe (1+extra) :=
  Comp.opsLe_bind Comp.opsLe_coin fun b _ => Comp.opsLe_pay_pure extra (x.advance m k b)
end Cursor
def rounds (m r : ℕ) := r * (Nat.clog 2 m + 1)
def ops (m r : ℕ) := 29 * r * (Nat.clog 2 m + 1) + 18

/-- Six setup instructions, a fair bit and 25 updates per round, and nine return instructions.
The bounded loop additionally charges each taken edge and its exit. -/
def model (input : ℕ × ℕ) : Comp ℤ :=
  let (m,r) := input
  let k := Nat.clog 2 m
  ((Comp.pay 6 (Comp.pure (Cursor.start k r))).bind
    (Comp.loop (Cursor.active k r) (Cursor.counted m k 25) 3 3 (rounds m r))).bind
    fun x => Comp.pay 9 (Comp.pure (x.output : ℤ))

theorem model_value (m r : ℕ) (hm : 0 < m) :
    (model (m,r)).value = (Random.boundedUniform m r).map tag := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [model,Comp.value_bind,Comp.value_pay,Comp.value_pure,PMF.pure_bind]
  change PMF.map (fun x : Cursor => (x.output : ℤ)) _ = _
  rw [Cursor.finish_law,Cursor.future_start]
  · rfl
  · exact le_rfl
  · exact le_rfl
  · exact Cursor.remaining_le _ _ _ le_rfl le_rfl

theorem model_ops (m r : ℕ) : (model (m,r)).OpsLe (ops m r) := by
  let k := Nat.clog 2 m
  have h := Comp.opsLe_bind (Comp.opsLe_bind (Comp.opsLe_pay_pure 6 (Cursor.start k r))
    (fun x _ => Comp.opsLe_loop (guard := Cursor.active k r) 3 3 (rounds m r) (Cursor.counted_ops m k 25) x))
    (fun x _ => Comp.opsLe_pay_pure 9 (x.output : ℤ))
  convert h using 1 <;> try rfl
  change 29*r*(Nat.clog 2 m+1)+18 = 6+(r*(Nat.clog 2 m+1)*(1+25+3)+3)+9
  ring

end LinftySVP.Layered.Pilot.CoordinateDraw
