import LinftySVP.Layered.Impl.Terminal.MatrixStart

/-! The complete installed determinant call on the original basis or a
specified unit-column replacement. Includes both matrix fills, Bird and
the final signed load; no pre-filled matrix is a caller assumption. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.MatrixFill
open Algorithm Structured Model Kit Prime.Prepare
open Prime.Prepare.Bird (outerRegs workSet)
open private Machine.determinant from LinftySVP.Layered.Impl.Terminal.Index
open private Bird.last_signed from LinftySVP.Layered.Impl.Terminal.Bird

def sweepRegs := ({147,ctl,140,142} : Finset ℕ) ∪ cellRegs
def detRegs := headRegs ∪ sweepRegs ∪ insert 63 outerRegs ∪ {184}
def detWrites (M n : ℕ) := detRegs ∪ Finset.Ico M (M+3*(n*n))
def detFuel (n : ℕ) := (23*n+10)*n+100*(n+1)^4+20
def signed (a : Input) (j : Fin a.n) (k : Option (Fin a.n)) := Label.parity a.n*(matrix a j k).det

def birdLayout (w : Window) (M n : ℕ) (lo : 257 < M) (room : M+3*(n*n) ≤ w.hi) :
    Prime.Prepare.Bird.Layout w n where
  a := M
  f := M+n*n
  g := M+n*n+n*n
  lowA := lo
  lowF := by omega
  lowG := by omega
  capA := by omega
  capF := by omega
  capG := by omega
  af := Finset.disjoint_left.mpr (by intro j hj hk; simp [cellRange] at hj hk; omega)
  ag := Finset.disjoint_left.mpr (by intro j hj hk; simp [cellRange] at hj hk; omega)
  fg := Finset.disjoint_left.mpr (by intro j hj hk; simp [cellRange] at hj hk; omega)

private theorem sweep_subset {w : Window} {n M} {sep room} :
    sweepCells (staged (w := w) (n := n) (M := M) sep room) ⊆ sweepRegs ∪ Finset.Ico M (M+2*(n*n)) := by
  intro x h
  simp only [sweepCells,sweepRegs,staged,areaWrites,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union,
    Finset.mem_Ico,Nat.add_zero] at h ⊢
  rcases h with h|h|h|h|h|h|h|h <;> first | exact .inr ⟨by omega,by omega⟩ | tauto

theorem signed_width (a : Input) (j : Fin a.n) (k : Option (Fin a.n)) {w : Window} (wide : stdWidth a ≤ w.width) :
    bits (signed a j k) ≤ (w.env 0).width := by
  let A := flat (matrix a j k)
  have eqn := Bird.last_signed a.valid.1 A (flat_size _)
  change Bird.stage a.n (flat (matrix a j k)) (a.n-1) 0 0 = Label.parity a.n*(Matrix.ofArray _ _).det at eqn
  rw [flat_matrix] at eqn
  have grow := Bird.stage_bound a A (matrix_bound a j k) (a.n-1) 0 a.valid.1 0 a.valid.1
  rw [show Bird.stage a.n A (a.n-1) 0 0=signed a j k from eqn] at grow
  have le : Prime.Prepare.Bird.bound a (a.n-1) ≤ Prime.Prepare.Bird.bound a (a.n+1) :=
    Nat.pow_le_pow_right (by unfold Prime.Prepare.Bird.growth Prime.Prepare.Bird.unit; positivity) (by omega)
  exact (Nat.size_le_size (grow.trans le)).trans (Prime.Prepare.Bird.bound_word a wide (t := a.n) le_rfl)

theorem determinant_run {a : Input} {w : Window} {s M : ℕ} {m : Memory} (j : Fin a.n) (k : Option (Fin a.n))
    (raw : Packet.Stored m (w.ptr+2) (pairs (entries a.B))) (base : m 0=w.ptr) (rest : Bootstrap.Restored s m)
    (mat : m (s+36)=M) (dim : m (s+37)=a.n) (select : m 180=selector k) (pivot : m 181=j.val)
    (den : m 182=denominator a.B) (lo : 257 < s) (slots : s+37 < w.hi)
    (sep : w.ptr+2+2*(a.n*a.n) ≤ M) (room : M+3*(a.n*a.n) ≤ w.hi) (wide : stdWidth a ≤ w.width) :
    ∃ u ticks, Steps w Machine.determinant m u ticks ∧ ticks ≤ detFuel a.n ∧
      SameOutside (detWrites M a.n) m u ∧ u 184=signed a j k ∧ u 63=((matrix a j k).det.natAbs : ℤ) := by
  have above := w.above
  let l := birdLayout w M a.n (by omega) room
  let A := flat (matrix a j k)
  obtain ⟨head,f,h,init⟩ := header_path j k raw base rest mat dim select pivot den lo slots sep room wide
  obtain ⟨t,k₁,loop,fuel,g,done⟩ := sweep init h.row h.count ((f 240 (by decide)).trans rest.zero)
  have scanFrame := g.mono sweep_subset
  have bank (x : ℕ) (small : x ≤ 257) (reg : x ∉ sweepRegs) := scanFrame x (by simp [reg,Finset.mem_Ico]; omega)
  have read (i c : ℕ) (hi : i<a.n) (hc : c<a.n) :
      t (M+(i*a.n+c))=BirdDet.get a.n A i c ∧ t (M+a.n*a.n+(i*a.n+c))=BirdDet.get a.n A i c := by
    have both := done.copies (i*a.n+c) (Prime.Prepare.Bird.offset_lt hi hc)
    simpa only [modelWords,staged,A,BirdDet.get_eq,Nat.mul_comm a.n i] using both
  have data : Prime.Prepare.Bird.Data l (BirdDet.get a.n A) (BirdDet.get a.n A) t :=
    ⟨(bank 60 (by decide) (by decide)).trans h.origin,(bank 61 (by decide) (by decide)).trans h.front,
     (bank 62 (by decide) (by decide)).trans h.back,done.dim,(bank 3 (by decide) (by decide)).trans h.one,
     (bank 5 (by decide) (by decide)).trans h.zero,fun i hi c hc => (read i c hi hc).1,fun i hi c hc => (read i c hi hc).2⟩
  obtain ⟨u,k₂,front,pass,charge,hf,ptr,_,top,signedCell,abs⟩ :=
    Bird.determinant_path a w l t A (flat_size _) (matrix_bound a j k) data wide
  change u front=Label.parity a.n*(Matrix.ofArray (flat (matrix a j k)) _).det at signedCell
  change u 63=((Matrix.ofArray (flat (matrix a j k)) _).det.natAbs : ℤ) at abs
  rw [flat_matrix] at signedCell abs
  change u front=signed a j k at signedCell
  have fw : addressBits front ≤ (w.env 0).width := Merge.Rank.address_word w top.le
  have last : Steps w (.atom (.load 184 61)) u (u.update 184 (signed a j k)) 1 := by
    simpa [Named.Op.lower,Main.bank,Op.eval,ptr,signedCell] using
      Steps.atom (w := w) (m := u) (.load (184 : Fin 256) 61) (by intro r h; cases h) (by
        simp [safeOp,Named.Op.lower,Main.bank,Op.instruction,memoryAddresses,operands,ptr,signedCell,fw,signed_width a j k wide]; omega)
  have all := head.seq (loop.seq (pass.seq (last.seq (Steps.skip w _))))
  refine ⟨_,_,all,by unfold detFuel; omega,?_,by simp,by simpa [Finsupp.update_apply] using abs⟩
  have f' : headRegs ⊆ detWrites M a.n := by intro x hx; simp [detWrites,detRegs,hx]
  have g' : sweepRegs ∪ Finset.Ico M (M+2*(a.n*a.n)) ⊆ detWrites M a.n := by
    intro x hx; rcases Finset.mem_union.mp hx with h|h
    · simp [detWrites,detRegs,h]
    · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp h).1,by have := (Finset.mem_Ico.mp h).2; omega⟩)
  have h' : insert 63 (workSet l) ⊆ detWrites M a.n := by
    intro x hx
    simp only [workSet,l,birdLayout,Finset.mem_insert,Finset.mem_union,cellRange,Finset.mem_Ico] at hx
    rcases hx with h|h|h|h
    · simp [detWrites,detRegs,h]
    · simp [detWrites,detRegs,h]
    all_goals exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  exact (((f.mono f').trans (scanFrame.mono g')).trans (hf.mono h')).update (by simp [detWrites,detRegs]) _

end LinftySVP.Layered.Main.Impl.Terminal.Directory.MatrixFill
