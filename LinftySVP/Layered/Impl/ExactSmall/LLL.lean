import LinftySVP.Layered.Impl.ExactSmall.Install

/-! The physical LLL driver tests a one-word continuation flag. The
model's potential gives termination on the same sequence of swaps; the
driver needs no machine computation of the potential or its encoded size. -/

namespace LinftySVP.Layered.Main.Impl.ExactSmall.LLL
open Algorithm Structured Kit C5 Preprocessing
open private C5.ArithmeticProof.reduceChange C5.ArithmeticProof.initial_basis C5.ArithmeticProof.next_bound
  C5.ArithmeticProof.initial_bound C5.ArithmeticProof.step_none C5.ArithmeticProof.step_some
  C5.ArithmeticProof.combine_unit C5.ArithmeticProof.swap_unit from LinftySVP.Layered.Proofs.C5.Arithmetic
open private C5.lll_one_charge from LinftySVP.Layered.Proofs.C5.Cost
open private C14.work_bind C14.work_arithmetic from LinftySVP.Layered.Proofs.C14.Cost

def change {n} (B : Mat n n) (U : Change n) := combine U (sizeReductionChange (applyChange B U) 0)
def fee {n} (B : Mat n n) (U : Change n) := arithmeticFee
  (C5.width B + C5.width (applyChange B U) + C5.width (applyChange B (change B U)) +
    C5.width (FasterSVP.GDD26.intMatrixRat (change B U)))

inductive Reach {n} (B : Mat n n) : Change n → Prop
  | start : Reach B 1
  | swap {U i j} : Reach B U → badPair (applyChange B (change B U)) = some (i,j) →
      Reach B (combine (change B U) (swapCols i j))

theorem Reach.unit {n} {B : Mat n n} {U} (h : Reach B U) : IsUnit U.det := by
  induction h with
  | start => simp
  | swap _ _ ih =>
    exact C5.ArithmeticProof.combine_unit
      (C5.ArithmeticProof.combine_unit ih (sizeReductionChange_isUnit _ 0)) (C5.ArithmeticProof.swap_unit ..)

def returned {n} (B : Mat n n) (U : Change n) (w : Window) (m : Memory) : Prop :=
  let V := change B U
  match badPair (applyChange B V) with
  | none => m 100 = 0 ∧ PacketData w (Model.wordsB (applyChange B V)) m
  | some (i,j) => m 100 = 1 ∧ PacketData w (Model.wordsB (applyChange B (combine V (swapCols i j)))) m

/-- One entire deterministic size-reduction pass, the first failed Lovász
comparison if present, and its swap. Inputs are precisely reachable matrices. -/
def Pass (N : ℕ) (text : Text) : Prop :=
  ∀ (a : Input) (_ : a.n < N) (w : Window) (m : Memory) (U : Change a.n), Reach a.B U →
    sized w a 2 (Model.wordsB a.B) → m 100 = 1 → PacketData w (Model.wordsB (applyChange a.B U)) m →
    ∃ u k, Steps w text m u k ∧ k+3 ≤ fee a.B U ∧ SameOutside (footprint w) m u ∧ returned a.B U w u

def start : Ops := [.const 100 1]
def code (pass : Text) : Text := .seq (block start) (.whilePos 100 pass)

private theorem updatePacket {w : Window} {xs m} (p : PacketData w xs m) {i : ℕ}
    (lo : 2 < i) (hi : i ≤ 256) (value : ℤ) : PacketData w xs (m.update i value) := by
  have above := w.above
  refine ⟨?_,?_,?_,?_,p.room,?_,?_⟩
  · simpa [Finsupp.update_apply,show 0 ≠ i by omega] using p.base
  · simpa [Finsupp.update_apply,show 1 ≠ i by omega] using p.brkReg
  · simpa [Finsupp.update_apply,show 2 ≠ i by omega] using p.top
  · simpa [Finsupp.update_apply,show 257 ≠ i by omega] using p.brk
  · simpa [Finsupp.update_apply,show w.ptr ≠ i by omega] using p.head
  · intro j hj
    simpa [Finsupp.update_apply,show w.ptr+1+j ≠ i by omega] using p.word j hj

private theorem charge_none {n f} (B : Mat n n) (U : Change n)
    (h : badPair (applyChange B (change B U)) = none) :
    (lllLoop B (f+1) U).work = fee B U := by
  change badPair (applyChange B (C5.ArithmeticProof.reduceChange B U)) = none at h
  rw [C5.lll_one_charge]
  simp only [h]
  simp only [Run.work, pure, paid,List.map_nil,List.sum_nil,Nat.add_zero,fee,change,C5.ArithmeticProof.reduceChange]

private theorem charge_some {n f} (B : Mat n n) (U : Change n) {i j}
    (h : badPair (applyChange B (change B U)) = some (i,j)) :
    (lllLoop B (f+1) U).work = fee B U + (lllLoop B f (combine (change B U) (swapCols i j))).work := by
  change badPair (applyChange B (C5.ArithmeticProof.reduceChange B U)) = some (i,j) at h
  rw [C5.lll_one_charge]
  simp only [h]
  change _ + _ + _ = _ + (_+_)
  rw [Nat.add_assoc]
  rfl

private theorem loop {N t} (pass : Pass N t) (a : Input) (small : a.n < N) (w : Window)
    (room : sized w a 2 (Model.wordsB a.B)) (f : ℕ) (U : Change a.n) (reach : Reach a.B U)
    (pot : lllPotential (denominator a.B) (applyChange a.B U) < (4/3 : ℚ)^f)
    (m : Memory) (flag : m 100 = 1) (p : PacketData w (Model.wordsB (applyChange a.B U)) m) :
    ∃ v k, Steps w (.whilePos 100 t) m v k ∧ k ≤ (lllLoop a.B f U).work+3 ∧
      SameOutside (footprint w) m v ∧ PacketData w (Model.wordsB (applyChange a.B (lllLoop a.B f U).out)) v := by
  have rank := Matrix.linearIndependent_cols_of_det_ne_zero a.valid.2
  have bankRoom : 256 < w.hi := by have := w.above; have := p.room; omega
  have ctlMem : ctl ∈ footprint w := Finset.mem_union_left _ (by decide)
  have word : bits (1 : ℤ) ≤ (w.env 0).width := ReduceBasis.addressWidth (show 1 ≤ w.hi by omega)
  induction f generalizing U m with
  | zero =>
    obtain ⟨z,hz,eqn⟩ := lll_potential_integral a.B rank U reach.unit
    rw [eqn,pow_zero] at pot
    exact False.elim ((not_lt_of_ge (show (1 : ℚ) ≤ z by exact_mod_cast hz)) pot)
  | succ f ih =>
    obtain ⟨v,i,step,paid,frame,ret⟩ := pass a small w m U reach room flag p
    let z := v.update ctl 1
    have keep : SameOutside (footprint w) m z := frame.update ctlMem 1
    have zflag : z 100 = v 100 := by simp [z,show ctl = 256 from rfl,Finsupp.update_apply]
    have on : 0 < m 100 := by rw [flag]; decide
    cases test : badPair (applyChange a.B (change a.B U)) with
    | none =>
      simp only [returned,test] at ret
      have off : ¬ 0 < z 100 := by rw [zflag,ret.1]; decide
      have zw : bits (z 100) ≤ (w.env 0).width := by rw [zflag,ret.1]; exact Nat.zero_le _
      have exitRun := Steps.whileDone (r := (100 : Fin 256)) (body := t) off bankRoom zw
      have out := updatePacket (updatePacket ret.2 (i := ctl) (by decide) (by decide) 1)
        (i := ctl) (by decide) (by decide) 1
      refine ⟨_,_,Steps.whileMore (r := (100 : Fin 256)) on bankRoom (flag ▸ word) step exitRun,?_,
        keep.update ctlMem 1,?_⟩
      · rw [charge_none a.B U test]; omega
      · rw [C5.ArithmeticProof.step_none a.B f U test]; exact out
    | some pair =>
      obtain ⟨i',j⟩ := pair
      simp only [returned,test] at ret
      have bound := C5.ArithmeticProof.next_bound a.B rank U reach.unit f i' j test pot
      have pk := updatePacket ret.2 (i := ctl) (by decide) (by decide) 1
      obtain ⟨u,k,rest,kc,out,result⟩ := ih _ (Reach.swap reach test) bound z (zflag.trans ret.1) pk
      refine ⟨_,_,Steps.whileMore (r := (100 : Fin 256)) on bankRoom (flag ▸ word) step rest,?_,keep.trans out,?_⟩
      · rw [charge_some a.B U test]; omega
      · rw [C5.ArithmeticProof.step_some a.B f U test]; exact result

/-- Instantiating the single pass suffices for the exact C5 prefix,
including its actual operation budget on every represented entry memory. -/
theorem contract {N t} (pass : Pass N t) : LLLContract N (code t) := by
  intro a small w m room data
  let P := lllPotential (denominator a.B) a.B
  let f := 4*(P.num.natAbs.size+1)
  have rank := Matrix.linearIndependent_cols_of_det_ne_zero a.valid.2
  obtain ⟨z,_,eqn⟩ := lll_potential_integral a.B rank 1 (by simp)
  rw [C5.ArithmeticProof.initial_basis] at eqn
  have initial : lllPotential (denominator a.B) (applyChange a.B 1) < (4/3 : ℚ)^f := by
    rw [C5.ArithmeticProof.initial_basis]; exact C5.ArithmeticProof.initial_bound P z eqn
  have br : 256 < w.hi := by have := w.above; have := data.room; omega
  have wo : bits 1 ≤ (w.env 0).width := ReduceBasis.addressWidth (show 1 ≤ w.hi by omega)
  have safe : safeBlock w start m := by
    simp [start,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,operands,memoryAddresses]; omega
  have touched : writesIn (footprint w) start m := by
    simp [start,writesIn,Named.Op.lower,bank,Op.writeAddress,footprint]
  have h := updatePacket data (i := 100) (by decide) (by decide) 1
  have st : evalBlock start m = m.update 100 1 := rfl
  have ready : PacketData w (Model.wordsB (applyChange a.B 1)) (evalBlock start m) := by
    rw [C5.ArithmeticProof.initial_basis,st]; exact h
  obtain ⟨v,k,run,kc,frame,out⟩ := loop pass a small w room f 1 (.start) initial (evalBlock start m)
    (by simp [st,Finsupp.update_apply]) ready
  have beginFee : 4 ≤ arithmeticFee (C5.width a.B+P.num.natAbs.size) := by
    have h := Nat.one_le_pow 8 (C5.width a.B+P.num.natAbs.size+2) (by omega)
    unfold arithmeticFee; omega
  refine ⟨v,_,(Steps.block _ safe).seq run,?_,(evalBlock_frame touched).trans frame,?_⟩
  · unfold lll
    rw [C14.work_bind,C14.work_arithmetic]
    change 1+k ≤ arithmeticFee (C5.width a.B+P.num.natAbs.size)+(lllLoop a.B f 1).work
    omega
  · change PacketData w (Model.wordsB (applyChange a.B (lllLoop a.B f 1).out)) v
    exact out

end LinftySVP.Layered.Main.Impl.ExactSmall.LLL
