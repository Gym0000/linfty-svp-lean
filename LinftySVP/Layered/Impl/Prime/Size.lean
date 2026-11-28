import LinftySVP.Layered.Impl.Prime.Prepare

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare
open Algorithm Structured Model Kit

def sizeCells (dst : Reg) : Finset ℕ := {38,dst.val,256}

private def counterBody (dst : Reg) : Ops := [.add dst dst 3, .ediv 38 38 4]

private theorem half {v : ℕ} (h : 0 < v) : (v/2).size+1 = v.size := by
  have l := congrArg List.length (Preprocessing.NatEncoding.bits_cons v h)
  simpa only [List.length_cons,Nat.size_eq_bits_len] using l.symm

local macro "scan_regs" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [counterBody,evalBlock,safeBlock,safeOp,
    Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,Finsupp.update_apply, *] <;>
  simp (config := {failIfUnchanged := false}) (disch := omega) only [ite_eq_left,ite_eq_right, *] <;>
  (repeat' apply And.intro) <;> first | assumption | exact True.intro | omega | skip)

private theorem count_path {w : Window} (dst : Reg) (d : dst.val ≠ 38) (d1 : dst.val ≠ 3) (d2 : dst.val ≠ 4)
    (space : ctl < w.hi) (small : bits (2 : ℤ) ≤ (w.env 0).width)
    (v j : ℕ) (m : Memory) (one : m 3 = 1) (two : m 4 = 2)
    (hv : m 38 = v) (hj : m dst.val = j) (word : bits (v : ℤ) ≤ (w.env 0).width)
    (total : bits ((j+v.size : ℕ) : ℤ) ≤ (w.env 0).width) :
    ∃ u, Steps w (.whilePos 38 (block (counterBody dst))) m u (5*v.size+3) ∧
      SameOutside (sizeCells dst) m u ∧ u dst.val = ((j+v.size : ℕ) : ℤ) := by
  have room : 256 < w.hi := space
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := (cast_bits_le (by decide : 1 ≤ 2)).trans small
  induction v using Nat.strong_induction_on generalizing j m with
  | h v ih =>
    by_cases h0 : v = 0
    · subst v
      have exit := Steps.whileDone (r := (38 : Reg)) (body := block (counterBody dst)) (m := m)
        (by change ¬0 < m 38; omega) space (hv ▸ word)
      refine ⟨_,by simpa using exit,(SameOutside.refl (sizeCells dst) m).update (by simp [sizeCells,show ctl = 256 from rfl]) 1,?_⟩
      simpa [show ctl = 256 from rfl,Finsupp.update_apply,ne_of_lt dst.isLt] using hj
    · have stepSize := half (v := v) (by omega)
      have jw := (cast_bits_le (show j ≤ j+v.size by omega)).trans total
      let u := evalBlock (counterBody dst) m
      let z := u.update ctl 1
      have keep : SameOutside (sizeCells dst) m z :=
        (evalBlock_frame (ops := counterBody dst) (by simp [writesIn,counterBody,Named.Op.lower,bank,
          Op.writeAddress,sizeCells])).update (by simp [sizeCells,show ctl = 256 from rfl]) 1
      have one' : z 3 = 1 := (keep 3 (by simp [sizeCells]; omega)).trans one
      have two' : z 4 = 2 := (keep 4 (by simp [sizeCells]; omega)).trans two
      have val : z 38 = ((v/2 : ℕ) : ℤ) := by dsimp [z,u]; rw [show ctl = 256 from rfl]; scan_regs
      have ctr : z dst.val = ((j+1 : ℕ) : ℤ) := by dsimp [z,u]; rw [show ctl = 256 from rfl]; scan_regs
      have eqn : j+1+(v/2).size = j+v.size := by omega
      obtain ⟨u',rest,restKeep,out⟩ := ih (v/2) (by omega) (j+1) z one' two' val ctr
        ((cast_bits_le (Nat.div_le_self v 2)).trans word) (eqn ▸ total)
      have all := Steps.whileMore (r := (38 : Reg)) (m := m) (by change 0 < m 38; omega)
        space (hv ▸ word) (Steps.block _ (by scan_regs)) rest
      refine ⟨u',?_,keep.trans restKeep,by simpa only [eqn] using out⟩
      convert all using 1; simp [counterBody]; omega

/-- The sign normalization and the final loop exit are both charged. No
read of the old scratch or destination is required. -/
theorem size_path {w : Window} (src dst : Reg) (d : dst.val ≠ 38) (d1 : dst.val ≠ 3)
    (d2 : dst.val ≠ 4) (space : ctl < w.hi) (small : bits (2 : ℤ) ≤ (w.env 0).width)
    (m : Memory) (zero : m 5 = 0) (one : m 3 = 1) (two : m 4 = 2)
    (word : bits (m src.val) ≤ (w.env 0).width) :
    ∃ u k, Steps w (sizeOf src dst) m u k ∧ k ≤ 5*(m src.val).natAbs.size+10 ∧
      SameOutside (sizeCells dst) m u ∧ u dst.val = ((m src.val).natAbs.size : ℕ) := by
  let v := m src.val
  have room : 256 < w.hi := space
  have sr := src.isLt
  have dr := dst.isLt
  have wz : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  let a := m.update 38 v
  have copy : Steps w (move 38 src) m a 1 := by
    have run := Steps.atom (w := w) (m := m) (.add 38 src 5)
      (by intro q; simp [Named.Op.lower]) (by scan_regs)
    simpa [move,a,v,Named.Op.lower,bank,Op.eval,zero] using run
  have keep : SameOutside (sizeCells dst) m a :=
    (SameOutside.refl _ m).update (by simp [sizeCells]) _
  have reg38 : a 38 = v := by simp [a]
  have sign : ∃ b q, Steps w (.ifPos 38 .skip (.atom (.sub 38 5 38))) a b q ∧ q ≤ 4 ∧
      SameOutside (sizeCells dst) a b ∧ b 38 = (v.natAbs : ℤ) := by
    by_cases pos : 0 < v
    · refine ⟨a,_,Steps.ifTrue (r := (38 : Reg)) (by change 0 < a 38; omega)
        space (reg38 ▸ word) (Steps.skip w a),by decide,SameOutside.refl _ _,?_⟩
      rw [reg38,Int.natAbs_of_nonneg pos.le]
    · have az : a 5 = 0 := by simp [a,Finsupp.update_apply,zero]
      have step := Steps.atom (w := w) (m := a) (.sub 38 5 38) (by intro q; simp [Named.Op.lower])
        (by have wv : bits v ≤ _ := word; scan_regs)
      refine ⟨_,4,Steps.ifFalse (r := (38 : Reg)) (by change ¬0 < a 38; omega)
        space (reg38 ▸ word) step,le_rfl,?_,?_⟩
      · exact ((SameOutside.refl (sizeCells dst) a).update (a := 38) (by simp [sizeCells]) _).update
          (by simp [sizeCells,show ctl = 256 from rfl]) 1
      · simp [show ctl = 256 from rfl,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,az,reg38,Int.ofNat_natAbs_of_nonpos (by omega : v ≤ 0)]
  obtain ⟨b,q,branch,bq,hb,value⟩ := sign
  let z := b.update dst.val 0
  have init : Steps w (.atom (.const dst 0)) b z 1 := by
    simpa [z,Named.Op.lower,bank,Op.eval] using
      (Steps.atom (w := w) (m := b) (.const dst 0) (by intro q; simp [Named.Op.lower]) (by scan_regs))
  have frame : SameOutside (sizeCells dst) m z :=
    (keep.trans hb).update (by simp [sizeCells]) 0
  have one' : z 3 = 1 := (frame 3 (by simp [sizeCells]; omega)).trans one
  have two' : z 4 = 2 := (frame 4 (by simp [sizeCells]; omega)).trans two
  have vw : bits (v.natAbs : ℤ) ≤ (w.env 0).width := word
  have bound := (cast_bits_le (Nat.size_le.mpr (Nat.lt_two_pow_self (n := v.natAbs)))).trans vw
  obtain ⟨u,loop,frame',out⟩ := count_path dst d d1 d2 space small v.natAbs 0 z one' two'
    (by simpa [z,Finsupp.update_apply,Ne.symm d] using value) (by simp [z]) vw (by simpa using bound)
  exact ⟨u,_,copy.seq (branch.seq (init.seq (loop.seq (Steps.skip w u)))),by dsimp [v] at *; omega,
    frame.trans frame',by simpa [v] using out⟩

end LinftySVP.Layered.Main.Impl.Prime.Prepare
