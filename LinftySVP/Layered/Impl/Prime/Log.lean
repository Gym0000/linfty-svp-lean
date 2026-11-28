import LinftySVP.Layered.Impl.Prime.Size

namespace LinftySVP.Layered.Main.Impl.Prime.Prepare
open Algorithm Structured Model Kit

def logCells (dst : Reg) := insert 39 (sizeCells dst)
theorem clog_pred_size {v : ℕ} (pos : 0 < v) : Nat.clog 2 v = (v-1).size := by
  apply le_antisymm
  · exact Nat.clog_le_of_le_pow (by have := Nat.lt_size_self (v-1); omega)
  · exact Nat.size_le.mpr (by have := Nat.le_pow_clog (by decide : 1 < 2) v; omega)

theorem clog_path {w : Window} (src dst : Reg) (m : Memory) (v : ℕ) (pos : 0 < v)
    (fresh : dst.val ≠ 38) (d1 : dst.val ≠ 3) (d2 : dst.val ≠ 4) (room : 256 < w.hi)
    (zero : m 5 = 0) (one : m 3 = 1) (two : m 4 = 2) (input : m src.val = v)
    (width : bits (v : ℤ) ≤ (w.env 0).width) :
    ∃ u k, Steps w (clogOf src dst) m u k ∧ k ≤ 5*(Nat.clog 2 v)+11 ∧ SameOutside (logCells dst) m u ∧
      u dst.val = (Nat.clog 2 v : ℕ) := by
  let x := m.update 39 ((v:ℤ)-1)
  have wv : addressBits v ≤ _ := width
  have w1 : bits (1:ℤ) ≤ (w.env 0).width := by change 1 ≤ _; simp [Window.env]
  have step : Steps w (.atom (.sub 39 src 3)) m x 1 := by
    simpa [x,Named.Op.lower,bank,Op.eval,input,one] using (Steps.atom (w := w) (m := m) (.sub 39 src 3)
      (by intro j; simp [Named.Op.lower]) (by
        simp [safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,input,one,wv,w1]; omega))
  have v' : x 39 = ((v-1 : ℕ) : ℤ) := by simp [x]; omega
  have w2 : bits (2:ℤ) ≤ (w.env 0).width := by change 2 ≤ _; simp [Window.env]
  obtain ⟨u,k,path,bound,frame,read⟩ := size_path (39:Reg) dst fresh d1 d2 room w2 x
    (by simp [x,Finsupp.update_apply,zero]) (by simp [x,Finsupp.update_apply,one])
    (by simp [x,Finsupp.update_apply,two]) (by change bits (x 39) ≤ _; rw [v']; exact (cast_bits_le (Nat.sub_le v 1)).trans width)
  change k ≤ 5*(x 39).natAbs.size+10 at bound
  change u dst.val = (((x 39).natAbs.size : ℕ) : ℤ) at read
  rw [v',Int.natAbs_natCast,← clog_pred_size pos] at bound read
  exact ⟨u,_,step.seq path,by omega,((SameOutside.refl (logCells dst) m).update
    (Finset.mem_insert_self ..) _).trans (frame.mono (Finset.subset_insert ..)),read⟩

end LinftySVP.Layered.Main.Impl.Prime.Prepare
