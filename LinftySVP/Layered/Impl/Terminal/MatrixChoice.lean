import LinftySVP.Layered.Impl.Terminal.MatrixEntry

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.MatrixFill
open Algorithm Structured Model Kit Prime.Prepare

structure Source (m : Memory) (D sel pivot row col p : ℕ) (q : ℚ) : Prop where
  one : m 241=1
  selector : m 180=sel
  pivotIndex : m 181=pivot
  rowIndex : m 140=row
  column : m 141=col
  pointer : m 143=p
  denominator : m 182=D
  numerator : m p=q.num
  entryDen : m (p+1)=(q.den : ℤ)

private theorem unit {w : Window} {m : Memory} {n row sel : ℕ} (r : m 140=row)
    (s : m 180=sel) (one : m 241=1) (rowLt : row < n) (limit : sel ≤ n)
    (space : n*n ≤ w.hi) (high : 256 < w.hi) :
    ∃ u k, Steps w unitEntry m u k ∧ k ≤ 7 ∧ SameOutside selectRegs m u ∧
      u 148 = (if row+1=sel then (1 : ℤ) else 0) := by
  have nle := (Nat.le_mul_of_pos_right n (show 0 < n by omega)).trans space
  have rwid : addressBits row ≤ (w.env 0).width := Merge.Rank.address_word w (by omega)
  have ow : bits (1 : ℤ) ≤ (w.env 0).width := Merge.Rank.address_word w (by omega : 1 ≤ w.hi)
  let v := m.update 149 ((row+1 : ℕ) : ℤ)
  have first : Steps w (.atom (.add 149 140 Machine.one)) m v 1 := by
    simpa [v,Named.Op.lower,bank,Op.eval,r,one] using Steps.atom (w := w) (m := m)
      (.add (149 : Fin 256) 140 Machine.one) (by intro d hd; cases hd)
      (by simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,r,one,rwid,ow]; omega)
  have cmp := compare (w := w) (m := v) (n := n) (K := 1) (yes := Machine.set 148 1) (no := Machine.set 148 0) 149 180
    (show v 149=((row+1 : ℕ) : ℤ) by simp [v]) (show v 180=(sel : ℤ) by simp [v,Finsupp.update_apply,s])
    (by omega) limit space high (if row+1=sel then 1 else 0) (fun t _ => by
      by_cases eqn : row+1=sel <;> simp only [eqn,if_true,if_false]
      all_goals
        refine ⟨_,1,Steps.atom _ (by intro d hd; cases hd) ?_,le_rfl,(SameOutside.refl _ t).update
          (a := 148) (by decide : 148 ∈ selectRegs) _,?_⟩
        · simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,ow,show bits 0=0 by rfl]; omega
        · simp [Named.Op.lower,bank,Op.eval,Finsupp.update_apply])
  obtain ⟨u,k,run,b,frame,out⟩ := cmp
  exact ⟨u,_,first.seq run,by omega,((SameOutside.refl selectRegs m).update (a := 149) (by decide) _).trans frame,out⟩

theorem select_path {w : Window} {m : Memory} {D sel pivot row col p n : ℕ} {q : ℚ}
    (src : Source m D sel pivot row col p q) (ri : row < n) (ci : col < n) (pi : pivot < n)
    (si : sel ≤ n) (lo : 257 < p) (room : p+1 < w.hi) (space : n*n ≤ w.hi)
    (dw : bits (D : ℤ) ≤ (w.env 0).width) (nw : bits q.num ≤ (w.env 0).width)
    (qw : bits (q.den : ℤ) ≤ (w.env 0).width) :
    ∃ u k, Steps w selectEntry m u k ∧ k ≤ 13 ∧ SameOutside selectRegs m u ∧ u 148=value D sel pivot row col q := by
  have nle := (Nat.le_mul_of_pos_right n (show 0<n by omega)).trans space
  have sw : bits (m 180) ≤ (w.env 0).width := src.selector ▸ Merge.Rank.address_word w (by omega)
  have high : ctl < w.hi := by change 256 < _; omega
  by_cases zero : sel=0
  · obtain ⟨run,frame,out⟩ := ordinary D p q src.one src.pointer src.denominator src.numerator src.entryDen lo room dw nw qw
    refine ⟨_,_,Steps.ifFalse (r := (180 : Fin 256)) (by change ¬0 < m 180; rw [src.selector,zero]; decide)
      high sw run,by decide,frame.update (by decide) 1,?_⟩
    simpa [Finsupp.update_apply,show ctl=256 by rfl,value,zero] using out
  · have cmp := compare (K := 7) (n := n) (yes := unitEntry) (no := block ordinaryOps) 141 181
      src.column src.pivotIndex ci.le pi.le space high (value D sel pivot row col q) (fun v f => by
      have keep (i : ℕ) (h : i ≠ 239) := f i (by simp [h])
      by_cases eqn : col=pivot
      · rw [ite_eq_left eqn]
        simpa [value,zero,eqn] using unit ((keep 140 (by decide)).trans src.rowIndex)
          ((keep 180 (by decide)).trans src.selector) ((keep 241 (by decide)).trans src.one) ri si space high
      · rw [ite_eq_right eqn]
        obtain ⟨run,frame,out⟩ := ordinary D p q ((keep 241 (by decide)).trans src.one)
          ((keep 143 (by decide)).trans src.pointer) ((keep 182 (by decide)).trans src.denominator)
          ((keep p (by omega)).trans src.numerator) ((keep _ (by omega)).trans src.entryDen) lo room dw nw qw
        exact ⟨_,5,run,by decide,frame,by simpa [value,eqn] using out⟩)
    obtain ⟨u,k,run,cost,fr,out⟩ := cmp
    exact ⟨u,_,Steps.ifTrue (r := (180 : Fin 256)) (by change 0 < m 180; rw [src.selector]; omega)
      high sw run,by omega,fr,out⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.MatrixFill
