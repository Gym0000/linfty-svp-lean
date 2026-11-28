import LinftySVP.Layered.Impl.Preprocess.RadiusWord

/-! Walk a row-major matrix by columns and sum the selected coordinate maxima. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Preprocess.Radius

open Algorithm Structured Model Kit FasterSVP.GDD26
open scoped BigOperators Classical

def chooseCoord (p : Fraction) (q : ℚ) := p.take (Fraction.absOf q)
def column (qs : List ℚ) := qs.foldl chooseCoord Fraction.zero

theorem abs_width {q : ℚ} {B : ℕ} (h : ∀ z ∈ wordsQ q, bits z ≤ B) :
    (Fraction.absOf q).width B := by
  refine ⟨?_,(h (q.den : ℤ) (by simp [wordsQ]))⟩
  change bits |q.num| ≤ B
  simpa only [FasterSVP.RAM.bits,Int.natAbs_abs] using h q.num (by simp [wordsQ])

theorem column_width {qs : List ℚ} {B : ℕ} (b : 1 ≤ B)
    (hs : ∀ q ∈ qs, ∀ z ∈ wordsQ q, bits z ≤ B) : (column qs).width B := by
  have aux (p : Fraction) (hp : p.width B) :
      (qs.foldl chooseCoord p).width B := by
    induction qs generalizing p with
    | nil => exact hp
    | cons q qs ih =>
      exact ih (fun z hz => hs z (List.mem_cons_of_mem _ hz)) _ (Fraction.take_width hp (abs_width (hs q (by simp))))
  exact aux Fraction.zero ⟨Nat.zero_le _,b⟩

private theorem max_iff (qs : List ℚ) (p : Fraction) (b : ℚ) :
    (qs.foldl chooseCoord p).value ≤ b ↔ p.value ≤ b ∧ ∀ q ∈ qs, |q| ≤ b := by
  induction qs generalizing p with
  | nil => simp
  | cons q qs ih =>
      simp only [List.foldl_cons,ih,chooseCoord,Fraction.take_value,Fraction.abs_value,max_le_iff,
        List.forall_mem_cons]
      tauto

theorem column_value {n : ℕ} (v : Vec n) :
    (column (List.ofFn v)).value = (Superlattice.exactInfNorm v : ℚ) := by
  have zero : Fraction.zero.value = 0 := by simp [Fraction.zero,Fraction.value]
  let f (j : Fin n) : ℚ≥0 := ⟨|v j|,abs_nonneg _⟩
  let sup := Finset.univ.sup f
  have eq : (Superlattice.exactInfNorm v : ℚ) = (sup : ℚ) := rfl
  rw [eq]
  have nn : 0 ≤ (column (List.ofFn v)).value := by
    have aux (qs : List ℚ) (p : Fraction) (h : 0 ≤ p.value) :
        0 ≤ (qs.foldl chooseCoord p).value := by
      induction qs generalizing p with
      | nil => exact h
      | cons q qs ih =>
        apply ih
        rw [chooseCoord,Fraction.take_value]
        exact h.trans (le_max_left ..)
    exact aux _ _ (by rw [zero])
  apply le_antisymm
  · apply (max_iff _ _ _).mpr
    refine ⟨by rw [zero]; exact sup.coe_nonneg,?_⟩
    intro q hq
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
    exact_mod_cast (Finset.le_sup (f := f) (Finset.mem_univ j) : f j ≤ sup)
  · let b : ℚ≥0 := ⟨_,nn⟩
    have le : sup ≤ b := by
      apply Finset.sup_le
      intro j hj
      have own := (max_iff (List.ofFn v) Fraction.zero ((column (List.ofFn v)).value)).mp le_rfl
      exact own.2 (v j) (List.mem_ofFn.mpr ⟨j,rfl⟩)
    exact_mod_cast le

def PairAt (m : Memory) (p : ℕ) (q : ℚ) : Prop := m p = q.num ∧ m (p+1) = (q.den : ℤ)

def ColAt (m : Memory) (p stride : ℕ) (qs : List ℚ) : Prop :=
  ∀ i (hi : i < qs.length), PairAt m (p+i*stride) qs[i]

private theorem col_cons {m : Memory} {p stride : ℕ} {q : ℚ} {qs : List ℚ}
    (h : ColAt m p stride (q::qs)) : PairAt m p q ∧ ColAt m (p+stride) stride qs := by
  refine ⟨?_,?_⟩
  · have e := h 0 (by simp)
    change PairAt m (p+0*stride) q at e
    simpa only [Nat.zero_mul,Nat.add_zero] using e
  · intro i hi
    have e := h (i+1) (by simpa using hi)
    change PairAt m (p+(i+1)*stride) qs[i] at e
    rwa [show p+(i+1)*stride = p+stride+i*stride by rw [Nat.succ_mul]; omega] at e

def readOps : Ops := [.load 46 41,.add 48 41 9,.load 47 48]
def nextOps : Ops := [.add 41 41 43,.sub 42 42 9]
def item : Text := .seq (block readOps) (.seq absCode (.seq selectMax (block nextOps)))
def scanColumn : Text := .whilePos 42 item
def columnRegs : Finset ℕ := {41,42,44,45,46,47,48,50,51,ctl}

private theorem column_subset : columnRegs ⊆ scanRegs := by decide

structure Position (m : Memory) (p stride len : ℕ) : Prop where
  ptr : m 41 = p
  count : m 42 = len
  delta : m 43 = stride
  one : m 9 = 1
  zero : m 10 = 0

local macro "column_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) [safeBlock,safeOp,writesIn,evalBlock,Named.Op.lower,
    bank,Op.instruction,Op.eval,Op.writeAddress,memoryAddresses,operands,Finsupp.update_apply, *] <;> omega)

private theorem load_pair {w : Window} {m : Memory} {p stride len : ℕ} {q : ℚ} {B : ℕ}
    (reg : Position m p stride len) (raw : PairAt m p q) (lo : 257 < p) (hi : p+1 < w.hi)
    (width : ∀ z ∈ wordsQ q, bits z ≤ B) (fit : B ≤ (w.env 0).width) :
    let u := evalBlock readOps m
    Steps w (block readOps) m u 3 ∧ SameOutside columnRegs m u ∧ u 46 = q.num ∧ u 47 = q.den := by
  obtain ⟨qn,qd⟩ := raw
  have ptr := reg.ptr
  have one := reg.one
  have pw : addressBits p ≤ (w.env 0).width := addrWord w (by omega)
  have pw1 : addressBits (p+1) ≤ (w.env 0).width := addrWord w hi.le
  have ow : bits 1 ≤ (w.env 0).width := addrWord w (a := 1) (by omega)
  have nw := (width q.num (by simp [wordsQ])).trans fit
  have dw : addressBits q.den ≤ (w.env 0).width := (width (q.den : ℤ) (by simp [wordsQ])).trans fit
  have add : (p : ℤ)+1 = ((p+1 : ℕ) : ℤ) := by omega
  have far (i : ℕ) (h : i ≤ 257) : p+1 ≠ i := by omega
  have safe : safeBlock w readOps m := by
    simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,readOps,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,ptr,one,qn,qd,add,far,pw,pw1,ow,nw,dw] <;> omega
  have writes : writesIn columnRegs readOps m := by
    simp [readOps,columnRegs,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame writes,?_,?_⟩
  all_goals simp (disch := omega) [-Nat.cast_add,-Int.natCast_add,readOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
    ptr,one,qn,qd,add,far]

private theorem next_pos {w : Window} {m : Memory} {p stride len : ℕ}
    (reg : Position m p stride (len+1)) (lo : 257 < p) (hi : p+stride ≤ w.hi)
    (count : len+1 ≤ w.hi) :
    let u := evalBlock nextOps m
    Steps w (block nextOps) m u 2 ∧ SameOutside columnRegs m u ∧
      Position (u.update ctl 1) (p+stride) stride len := by
  obtain ⟨pt,c,d,o,z⟩ := reg
  have pw : addressBits p ≤ (w.env 0).width := addrWord w (show p ≤ w.hi by omega)
  have dw : addressBits stride ≤ (w.env 0).width := addrWord w (show stride ≤ w.hi by omega)
  have cw : bits ((len : ℤ)+1) ≤ (w.env 0).width := by
    rw [show (len : ℤ)+1 = ((len+1 : ℕ) : ℤ) by omega]
    exact addrWord w count
  have ow : bits 1 ≤ (w.env 0).width := addrWord w (a := 1) (by omega)
  have frame : writesIn columnRegs nextOps m := by unfold nextOps columnRegs; column_eval
  refine ⟨Steps.block _ (by (unfold nextOps; column_eval)),evalBlock_frame frame,⟨?_,?_,?_,?_,?_⟩⟩
  all_goals
    simp [nextOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
      show ctl = 256 from rfl,pt,c,d,o,z] <;> omega

theorem column_scan {w : Window} {B : ℕ} (wide : 2*B+1 ≤ (w.env 0).width)
    (qs : List ℚ) (words : ∀ q ∈ qs, ∀ z ∈ wordsQ q, bits z ≤ B)
    {m : Memory} {p stride : ℕ} (pos : Position m p stride qs.length)
    (src : ColAt m p stride qs) (lo : 257 < p) (step : 2 ≤ stride)
    (limit : p+qs.length*stride ≤ w.hi) (best : Fraction)
    (init : best.atRegs m 44) (bw : best.width B) :
    ∃ u k, Steps w scanColumn m u k ∧ k ≤ 18*qs.length+3 ∧
      SameOutside columnRegs m u ∧ (qs.foldl chooseCoord best).atRegs u 44 := by
  induction qs generalizing m p best with
  | nil =>
    have off : m 42 = 0 := pos.count
    have room : 256 < w.hi := by simp only [List.length_nil,Nat.zero_mul,Nat.add_zero] at limit; omega
    let u := m.update ctl 1
    have keep : SameOutside columnRegs m u := (SameOutside.refl _ _).update (by decide) _
    exact ⟨u,3,Steps.whileDone (r := 42) (by change ¬0 < m 42; omega) room
      (by change bits (m 42) ≤ _; rw [off]; exact Nat.zero_le _),by simp,keep,
      ⟨by simpa [u,Finsupp.update_apply,show ctl = 256 from rfl] using init.1,
        by simpa [u,Finsupp.update_apply,show ctl = 256 from rfl] using init.2⟩⟩
  | cons q qs ih =>
    have lim : p+qs.length*stride+stride ≤ w.hi := by
      simpa only [List.length_cons,Nat.succ_mul,Nat.add_assoc] using limit
    have cnt := Nat.mul_le_mul_left qs.length (show 1 ≤ stride by omega)
    have nsum : qs.length ≤ qs.length*stride := by simpa using cnt
    have room : 256 < w.hi := by omega
    have qwide := words q (by simp)
    have fq := abs_width qwide
    obtain ⟨fr,src'⟩ := col_cons src
    let t := evalBlock readOps m
    obtain ⟨load,keep,n,d⟩ := load_pair pos fr lo (by omega) qwide (by omega : B ≤ (w.env 0).width)
    obtain ⟨v,k,absStep,cost,absKeep,num⟩ := abs_run q.num n ((keep 10 (by decide)).trans pos.zero)
      ((qwide _ (by simp [wordsQ])).trans (by omega)) room
    have frame := keep.trans (absKeep.mono (by decide : absRegs ⊆ columnRegs))
    have vBest : best.atRegs v 44 := ⟨(absKeep 44 (by decide)).trans
      ((evalBlock_frame (show writesIn {46,47,48} readOps m by simp [readOps,writesIn,Named.Op.lower,bank,Op.writeAddress]) 44 (by decide)).trans init.1),
      (absKeep 45 (by decide)).trans
      ((evalBlock_frame (show writesIn {46,47,48} readOps m by simp [readOps,writesIn,Named.Op.lower,bank,Op.writeAddress]) 45 (by decide)).trans init.2)⟩
    have vNew : (Fraction.absOf q).atRegs v 46 := ⟨num,(absKeep 47 (by decide)).trans d⟩
    obtain ⟨b,selection,bkeep,out⟩ := max_run best (Fraction.absOf q) vBest vNew bw fq
      ((frame 10 (by decide)).trans pos.zero) room wide
    have fm := frame.trans (bkeep.mono (by decide : maxRegs ⊆ columnRegs))
    have moves := (evalBlock_frame (show writesIn {41,42} nextOps b by simp [nextOps,writesIn,Named.Op.lower,bank,Op.writeAddress]))
    let u := (evalBlock nextOps b).update ctl 1
    have final : SameOutside columnRegs m u :=
      (fm.trans (moves.mono (by decide))).update (by decide) _
    have smallFrame : SameOutside {44,45,46,47,48,50,51,ctl} m b := by
      exact ((evalBlock_frame (show writesIn {46,47,48} readOps m by simp [readOps,writesIn,Named.Op.lower,bank,Op.writeAddress])).mono (by decide)).trans
        ((absKeep.mono (by decide)).trans (bkeep.mono (by decide)))
    have bpos : Position b p stride (qs.length+1) :=
      ⟨(smallFrame 41 (by decide)).trans pos.ptr,(smallFrame 42 (by decide)).trans pos.count,
       (fm 43 (by decide)).trans pos.delta,(fm 9 (by decide)).trans pos.one,(fm 10 (by decide)).trans pos.zero⟩
    obtain ⟨inc,_,upos⟩ := next_pos (w := w) bpos lo (by omega) (by omega)
    have bestU : (chooseCoord best q).atRegs u 44 := by
      obtain ⟨a,d⟩ := out
      refine ⟨?_,?_⟩
      · change u 44 = (best.take (Fraction.absOf q)).num
        simpa [u,Finsupp.update_apply,show ctl = 256 from rfl,moves 44 (by decide)] using a
      · change u 45 = ((best.take (Fraction.absOf q)).den : ℤ)
        simpa [u,Finsupp.update_apply,show ctl = 256 from rfl,moves 45 (by decide)] using d
    have colU : ColAt u (p+stride) stride qs := by
      intro i hi
      have e := src' i hi
      change u (p+stride+i*stride) = _ ∧ u (p+stride+i*stride+1) = _
      exact ⟨(scan_keeps (final.mono column_subset) (Or.inr (by omega))).trans e.1,
        (scan_keeps (final.mono column_subset) (Or.inr (by omega))).trans e.2⟩
    obtain ⟨last,j,rest,restCost,keep',result⟩ := ih (fun q h => words q (List.mem_cons_of_mem _ h))
      upos colU (by omega) (by omega) _ bestU (Fraction.take_width bw fq)
    have live : 0 < m 42 := by rw [pos.count]; simp
    have ww : bits (m 42) ≤ (w.env 0).width :=
      pos.count ▸ addrWord w (by simp; omega)
    refine ⟨last,_,Steps.whileMore (r := 42) live room ww
      (load.seq (absStep.seq (selection.seq inc))) rest,?_,final.trans keep',result⟩
    simp only [List.length_cons]
    omega

end LinftySVP.Layered.Main.Impl.Preprocess.Radius
