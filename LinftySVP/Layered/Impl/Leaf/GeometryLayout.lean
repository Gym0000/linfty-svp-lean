import LinftySVP.Layered.Impl.Leaf.VectorScan
import LinftySVP.Layered.Impl.Leaf.InverseRoot

/-! The proposal vector shares the portion of the spill formerly used for
determinant scratch. The coefficient row follows the immutable inverse. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.GeometryLayout

open Algorithm Structured Model Kit ReduceBasis VectorScan

structure Layout (w : Window) (n : ℕ) where
  basis : ℕ
  center : ℕ
  proposal : ℕ
  inverse : ℕ
  coeff : ℕ
  basisLow : 257 < basis
  basisEnd : basis+2*(n*n) ≤ center
  centerEnd : center+2*n ≤ proposal
  proposalEnd : proposal+2*n ≤ inverse
  inverseEnd : inverse+2*(n*n) ≤ coeff
  coeffEnd : coeff+2*n ≤ w.hi

variable {w : Window} {n : ℕ}

def matrixRow (p : ℕ) (i : Fin n) := vec (p+2*(i.val*n))

theorem matrix_fits {p : ℕ} (lo : 257 < p) (hi : p+2*(n*n) ≤ w.hi) (i : Fin n) :
    (matrixRow p i).fits w n := by
  apply fits (by omega)
  have scale := Nat.mul_le_mul_right n i.isLt
  change (i.val+1)*n ≤ n*n at scale
  rw [Nat.add_mul,Nat.one_mul] at scale
  change p+2*(i.val*n)+2*n ≤ w.hi
  omega

theorem row_cell {p : ℕ} (i j : Fin n) :
    (matrixRow p i).atIndex j.val ∈ cells p (n*n) ∧
      (matrixRow p i).atIndex j.val+1 ∈ cells p (n*n) := by
  have t := Prime.Prepare.Bird.offset_lt i.isLt j.isLt
  simp [matrixRow,vec,DotProduct.View.atIndex,cells,Finset.mem_Ico]
  omega

theorem within {p k : ℕ} {F : Finset ℕ} (h : ∀ i ∈ cells p k, i ∉ F) {m u : Memory}
    {v : Vec k} (keep : SameOutside F m u) (stored : (vec p).stores m v) : (vec p).stores u v :=
  fun i => VectorScan.keep keep (h _ (pair_at i).1) (h _ (pair_at i).2) (stored i)

theorem matrix_keep {p : ℕ} {A : RationalBasis n} {F : Finset ℕ}
    (h : ∀ i ∈ cells p (n*n), i ∉ F) {m u : Memory}
    (frame : SameOutside F m u) (stored : ∀ i : Fin n, (matrixRow p i).stores m (A i)) :
    ∀ i : Fin n, (matrixRow p i).stores u (A i) :=
  fun i j => VectorScan.keep frame (h _ (row_cell i j).1) (h _ (row_cell i j).2) (stored i j)

def forInput {a : Input} (w : Window) (d : GridData a.n) (c : Vec a.n)
    (fit : sized w a 5 (Request.leaf d c : Request a .leaf).payload) : Layout w a.n := by
  let q : Request a .leaf := .leaf d c
  let p := w.ptr+q.payload.length+1
  let x := InverseRoot.WorkspaceAt w q fit
  have hi : p+5*page a.n a.S ≤ w.hi := fit.1
  have out : x.output = p+6+3*(a.n*a.n) := rfl
  have cap := packet_capacity a.n a.S
  unfold packetPadding at cap
  have wire := Wire.size a d c
  have n2 := Nat.le_mul_self a.n
  have above := w.above
  refine ⟨Wire.basis w a.n,Wire.node w a.n,p+6,x.output,x.output+2*(a.n*a.n),?_,?_,?_,?_,le_rfl,?_⟩
  · unfold Wire.basis
    omega
  · unfold Wire.node Wire.meshPtr Wire.scale
    omega
  · unfold Wire.node Wire.meshPtr Wire.scale Wire.basis p q
    omega
  · rw [out]; omega
  · rw [out]; omega

structure Params {w : Window} {n : ℕ} (x : Layout w n) (m : Memory) : Prop where
  dim : m 27 = n
  two : m 178 = 2
  stride : m 179 = (2*n : ℕ)
  proposal : m 180 = x.proposal
  coeff : m 181 = x.coeff
  inverse : m 182 = x.inverse
  basis : m 183 = x.basis
  center : m 184 = x.center

def paramsCells : Finset ℕ := insert 27 (Finset.Icc 178 184)

theorem Params.keep {x : Layout w n} {m u : Memory} {F : Finset ℕ}
    (h : Params x m) (frame : SameOutside F m u) (apart : Disjoint paramsCells F) : Params x u := by
  have keep (i : ℕ) (hi : i ∈ paramsCells) := frame i (fun he => Finset.disjoint_left.mp apart hi he)
  exact ⟨(keep 27 (by decide)).trans h.dim,(keep 178 (by decide)).trans h.two,
    (keep 179 (by decide)).trans h.stride,(keep 180 (by decide)).trans h.proposal,
    (keep 181 (by decide)).trans h.coeff,(keep 182 (by decide)).trans h.inverse,
    (keep 183 (by decide)).trans h.basis,(keep 184 (by decide)).trans h.center⟩

theorem words_bounds {x : Layout w n} : 257 < x.center ∧ 257 < x.proposal ∧ 257 < x.inverse ∧
    257 < x.coeff ∧ n ≤ w.hi ∧ x.proposal+2*n ≤ w.hi ∧ x.center+2*n ≤ w.hi := by
  have := x.basisLow
  have := x.basisEnd
  have := x.centerEnd
  have := x.proposalEnd
  have := x.inverseEnd
  have := x.coeffEnd
  omega

/-- The cache established by the inverse initializer is read as the same
contiguous row views used by the physical dot-product operator. -/
theorem inverse_rows {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n} {m : Memory}
    (fit : sized w a 5 (Request.leaf d c : Request a .leaf).payload)
    (h : ∀ i j : Fin a.n, Rational.Pair m ((InverseRoot.WorkspaceAt w (.leaf d c) fit).atIndex i j)
      (rationalInverse d.gamma.basis i j)) :
    ∀ i : Fin a.n, (matrixRow (forInput w d c fit).inverse i).stores m (rationalInverse d.gamma.basis i) := by
  intro i j
  have eq : (matrixRow (forInput w d c fit).inverse i).atIndex j.val =
      (InverseRoot.WorkspaceAt w (.leaf d c) fit).atIndex i j := by
    let p := (InverseRoot.WorkspaceAt w (.leaf d c) fit).output
    change p+2*(i.val*a.n)+j.val*2 = p+2*(i.val*a.n+j.val)
    omega
  exact eq ▸ h i j

end LinftySVP.Layered.Main.Impl.Leaf.GeometryLayout
