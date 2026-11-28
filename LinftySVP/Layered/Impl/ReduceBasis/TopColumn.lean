import LinftySVP.Layered.Impl.ReduceBasis.TopCallees

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideMemory (Rule reg field basis change)

/-- The root owns the public basis plane, its frame, the projected matrix,
five-word record, compact coefficient, two square matrices, and high scratch. -/
structure ColumnLayout (n r : ℕ) where
  packet : ℕ
  fp : ℕ
  projection : ℕ
  record : ℕ
  coeff : ℕ
  embed : ℕ
  matrix : ℕ
  work : ℕ
  above : 257<packet
  packetEnd : packet+2*(n*n) ≤ fp
  frameEnd : fp+96 ≤ projection
  projectEnd : projection+2*(n*r) ≤ record
  recordEnd : record+5 ≤ coeff
  coeffEnd : coeff+r ≤ embed
  embedEnd : embed+2*(n*n) ≤ matrix
  matrixEnd : matrix+2*(n*n) ≤ work

def columnLayout (w : Window) (n r : ℕ) (bounded : r≤n) : ColumnLayout n r :=
  let fp := frameBase w n
  ⟨w.ptr+2,fp,projectBase fp,recordBase fp n,coeffBase fp n,embedBase fp n,productBase fp n,workBase fp n,
    by have := w.above; omega,(packetEnd w n).le,le_rfl,
    Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left n bounded)) _,
    le_rfl,Nat.add_le_add_left bounded _,le_rfl,le_rfl⟩

def ColumnLayout.multiply {n r} (c : ColumnLayout n r) : SlideMemory.MatrixRoom n n := by
  have h := c.above; have pr := c.packetEnd; have fs := c.frameEnd; have sc := c.projectEnd
  have rd := c.recordEnd; have ze := c.coeffEnd; have ec := c.embedEnd; have en := c.matrixEnd
  exact ⟨c.fp,c.packet,c.embed,c.matrix,c.work,by omega,by change c.fp+96 ≤ c.work; omega,
    ⟨h,Or.inl pr⟩,⟨by omega,Or.inr (by change c.fp+96 ≤ c.embed; omega)⟩,
    ⟨by omega,Or.inr (by change c.fp+96 ≤ c.matrix; omega)⟩,by omega,by omega,en⟩

def columnInputs {n r} (c : ColumnLayout n r) (j : ℕ) (B : RationalBasis n) :=
  [reg 3 c.fp,reg 1 257,reg 257 c.fp,field c.fp 0 n,field c.fp 1 n,field c.fp 2 c.packet,
   field c.fp 6 j,field c.fp 11 c.work,field c.fp 19 c.projection,field c.fp 20 c.coeff,
   field c.fp 22 c.embed,field c.fp 23 c.matrix,field c.fp 24 c.record,field c.fp 40 0,
   field c.fp 41 1,basis c.packet B]

def columnArea {n r} (c : ColumnLayout n r) (hi : ℕ) :=
  Finset.Ico 3 257 ∪ {c.fp+6,c.fp+18,c.fp+42,c.fp+43,c.fp+48} ∪ Finset.Ico (c.fp+26) (c.fp+39) ∪
    Finset.Ico c.packet (c.packet+2*(n*n)) ∪ Finset.Ico c.projection hi

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
