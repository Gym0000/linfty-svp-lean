import LinftySVP.Layered.Impl.ReduceBasis.Traversal
import LinftySVP.Layered.Proofs.C5.Voronoi

/-! Physical MV13 parity-table key, including negative coefficients. The
highest indexed coordinate is visited first; coordinate zero is the low bit. -/

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Parity
open Algorithm Structured Kit C5

private def setup : Ops := [.const 82 0, .add 83 81 82, .const 84 1, .const 85 2]
private def digit : Ops := [.sub 83 83 84, .add 86 80 83, .load 87 86,
  .emod 87 87 85, .mul 82 82 85, .add 82 82 87]
def code : Text := .seq (block setup) (.whilePos 83 (block digit))
def writes : Finset ℕ := insert ctl (Finset.Icc 82 87)

private structure Regs (p n a : ℕ) (m : Memory) : Prop where
  base : m 80=p
  remaining : m 83=n
  value : m 82=a
  one : m 84=1
  two : m 85=2

private theorem startPath {w : Window} {m : Memory} {p n : ℕ} (base : m 80=p)
    (rank : m 81=n) (above : 257<p) (cap : p+n≤w.hi) :
    let v := evalBlock setup m
    Steps w (block setup) m v 4 ∧ SameOutside writes m v ∧ Regs p n 0 v := by
  have ow : bits (1:ℤ) ≤ (w.env 0).width := addressWidth (show 1≤w.hi by omega)
  have tw : bits (2:ℤ) ≤ (w.env 0).width := addressWidth (show 2≤w.hi by omega)
  have zw : bits (0:ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have nw : addressBits n ≤ (w.env 0).width := addressWidth (by omega)
  have safe : safeBlock w setup m := by
    simp [setup,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,operands,
      memoryAddresses,Finsupp.update_apply,rank]; omega
  have touched : writesIn writes setup m := by simp [writes,setup,writesIn,Named.Op.lower,bank,Op.writeAddress]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_⟩
  constructor <;> simp [setup,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,base,rank]

private theorem digitPath {w : Window} {m : Memory} {p n a S : ℕ} {x : ℤ}
    (reg : Regs p (n+1) a m) (cell : m (p+n)=x) (above : 257<p) (cap : p+n<w.hi)
    (wx : bits x ≤ (w.env 0).width) (ha : a<2^S) (budget : S+1 ≤ (w.env 0).width) :
    let v := evalBlock digit m
    let b := 2*a+(x%2).toNat
    Steps w (block digit) m v 6 ∧ SameOutside writes m v ∧
      Regs p n b (v.update ctl 1) ∧ b<2^(S+1) := by
  have nonneg := Int.emod_nonneg x (by decide : (2:ℤ)≠0)
  have lt := Int.emod_lt_of_pos x (by decide : (0:ℤ)<2)
  have bit : (x%2).toNat<2 := by omega
  have bitsA : addressBits a ≤ (w.env 0).width := (Nat.size_le.mpr ha).trans (by omega)
  have twice : bits ((a : ℤ)*2) ≤ (w.env 0).width := by
    have h : a*2<2^(S+1) := by rw [pow_succ]; omega
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (show bits ((a*2 : ℕ) : ℤ) ≤ (w.env 0).width from (Nat.size_le.mpr h).trans budget)
  have bitW : bits (x%2) ≤ (w.env 0).width := by
    rcases (by omega : x%2=0 ∨ x%2=1) with h|h <;> rw [h]
    · exact Nat.zero_le _
    · exact addressWidth (show 1 ≤ w.hi by omega)
  have pW : addressBits p ≤ (w.env 0).width := addressWidth (by omega)
  have nW : addressBits n ≤ (w.env 0).width := addressWidth (by omega)
  have countW : bits ((n : ℤ)+1) ≤ (w.env 0).width := by
    simpa only [Nat.cast_add,Nat.cast_one] using (addressWidth (w := w) (x := n+1) (by omega))
  have pointer : bits ((p : ℤ)+n) ≤ (w.env 0).width := by simpa only [Nat.cast_add] using addressWidth cap.le
  have index : ((p : ℤ)+n).toNat=p+n := by rw [← Nat.cast_add,Int.toNat_natCast]
  have ow : bits (1:ℤ) ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  have tw : bits (2:ℤ) ≤ (w.env 0).width := addressWidth (show 2 ≤ w.hi by omega)
  obtain ⟨rp,rn,ra,one,two⟩ := reg
  have safe : safeBlock w digit m := by
    simp (disch := omega) [digit,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,ite_eq_right,rp,rn,ra,one,two,index,cell]; omega
  have touched : writesIn writes digit m := by simp [digit,writesIn,Op.writeAddress,Named.Op.lower,bank,writes]
  refine ⟨Steps.block _ safe,evalBlock_frame touched,?_,by rw [pow_succ]; omega⟩
  constructor <;> simp (disch := omega) [digit,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ite_eq_right,
    show ctl=256 from rfl,rp,rn,ra,one,two,index,cell,Int.toNat_of_nonneg nonneg,mul_comm]

private theorem parity_last {n} (z : Coeff (n+1)) :
    C5.parity z = C5.parity (fun i : Fin n => z i.castSucc) + 2^n*((z (Fin.last n))%2).toNat := by
  unfold C5.parity
  rw [Fin.sum_univ_castSucc]; rfl

private theorem loopPath {w : Window} (n : ℕ) (p : ℕ) (above : 257<p) (cap : p+n≤w.hi)
    (z : Coeff n) (ww : ∀ i, bits (z i)≤(w.env 0).width) (a S : ℕ) (ha : a<2^S)
    (budget : n+S≤(w.env 0).width) (m : Memory) (reg : Regs p n a m)
    (rep : ∀ i : Fin n, m (p+i.val)=z i) :
    ∃ u, Steps w (.whilePos 83 (block digit)) m u (9*n+3) ∧ SameOutside writes m u ∧
      u 82 = (C5.parity z + 2^n*a : ℕ) := by
  have ctlRoom : ctl < w.hi := by change 256 < _; omega
  have width : bits (m 83) ≤ (w.env 0).width := reg.remaining ▸ addressWidth (show n ≤ w.hi by omega)
  have member : ctl ∈ writes := Finset.mem_insert_self ..
  induction n generalizing a S m with
  | zero =>
    have off : ¬0 < m 83 := by rw [reg.remaining]; decide
    exact ⟨_,Steps.whileDone off ctlRoom width,(SameOutside.refl writes m).update member 1,
      by simp [C5.parity,show ctl=256 from rfl,Finsupp.update_apply,reg.value]⟩
  | succ n ih =>
    let last := Fin.last n
    obtain ⟨step,same,data,nextSmall⟩ := digitPath reg (rep last) above (by omega) (ww last) ha (by omega)
    have keep := same.update member 1
    have tail (i : Fin n) := (keep (p+i.val) (by simp [writes,show ctl=256 from rfl]; omega)).trans (rep i.castSucc)
    obtain ⟨u,rest,frame,val⟩ := ih (by omega) (fun i => z i.castSucc) (fun i => ww i.castSucc)
      _ (S+1) nextSmall (by omega) _ data tail (data.remaining ▸ addressWidth (w := w) (show n ≤ w.hi by omega))
    have on : 0 < m 83 := by rw [reg.remaining]; positivity
    have runLoop := Steps.whileMore (r := (83 : Fin 256)) on ctlRoom width step rest
    refine ⟨u,by simpa only [show 9*(n+1)+3 = 1+6+2+(9*n+3) by omega] using runLoop,keep.trans frame,?_⟩
    rw [parity_last,pow_succ]
    convert val using 2
    dsimp [last]
    ring

/-- Input pointer at 80, count at 81, result at 82. The arbitrary signed
input array and every disjoint caller cell survive the traversal. -/
theorem run {w : Window} {m : Memory} {d p : ℕ} (z : Coeff d) (base : m 80=p) (rank : m 81=d)
    (above : 257<p) (cap : p+d≤w.hi) (fitsKey : d≤(w.env 0).width)
    (ww : ∀ i, bits (z i)≤(w.env 0).width) (rep : ∀ i : Fin d, m (p+i.val)=z i) :
    ∃ u, Steps w code m u (9*d+7) ∧ SameOutside writes m u ∧ u 82=(C5.parity z : ℤ) := by
  obtain ⟨start,keep,data⟩ := startPath base rank above cap
  have r (i : Fin d) := (keep (p+i.val) (by simp [writes,show ctl=256 from rfl]; omega)).trans (rep i)
  obtain ⟨u,loop,frame,val⟩ := loopPath d p above cap z ww 0 0 (by decide) (by omega) _ data r
  refine ⟨u,?_,keep.trans frame,by simpa using val⟩
  exact (show 9*d+7 = 4+(9*d+3) by omega) ▸ start.seq loop

end LinftySVP.Layered.Main.Impl.ReduceBasis.Parity
