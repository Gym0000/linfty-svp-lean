import LinftySVP.Layered.Impl.Build.VectorPrep
import LinftySVP.Layered.Impl.Build.VectorCursors
import LinftySVP.Layered.Impl.Build.CoreFrame

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.RightCore
open Algorithm Structured Model Kit
open scoped Matrix
open private Candidate.IntegerPreimage.KernelRegs.mk Candidate.IntegerPreimage.KernelRegs.one
  Candidate.IntegerPreimage.KernelRegs.zero Candidate.IntegerPreimage.KernelRegs.dim Candidate.IntegerPreimage.KernelRegs.matrix
  Candidate.IntegerPreimage.KernelRegs.vector Candidate.IntegerPreimage.KernelRegs.gram Candidate.IntegerPreimage.KernelRegs.normal
  Candidate.IntegerPreimage.KernelRegs.adj Candidate.IntegerPreimage.KernelRegs.product Candidate.IntegerPreimage.KernelRegs.square
  Candidate.IntegerPreimage.gramAddr Candidate.IntegerPreimage.productAddr Candidate.IntegerPreimage.areaEnd
  Candidate.matrix_index from LinftySVP.Layered.Impl.Candidate

theorem ForSolve.keep {x : Ctx} {i D m u} (r : ForSolve x i D m)
    (eqn : ∀ j : ℕ, j ≤ 50 ∨ 149 ≤ j ∧ j ≤ 189 → u j = m j) : ForSolve x i D u := by
  have ks : Registers x.a.n (area x) u := Candidate.IntegerPreimage.KernelRegs.mk
    ((eqn 4 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.one r.headers)) ((eqn 5 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.zero r.headers))
    ((eqn 7 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.dim r.headers)) ((eqn 43 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.matrix r.headers))
    ((eqn 44 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.vector r.headers)) ((eqn 45 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.gram r.headers))
    ((eqn 46 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.normal r.headers)) ((eqn 47 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.adj r.headers))
    ((eqn 48 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.product r.headers)) ((eqn 50 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.square r.headers))
  exact ⟨ks,(eqn 40 (by omega)).trans r.dim,(eqn 189 (by omega)).trans r.saved,(eqn 186 (by omega)).trans r.den,
    (eqn 149 (by omega)).trans r.zero,(eqn 150 (by omega)).trans r.one,(eqn 153 (by omega)).trans r.two,
    (eqn 178 (by omega)).trans r.left,(eqn 160 (by omega)).trans r.current,(eqn 179 (by omega)).trans r.dest⟩

def rhsText : List Text := [block rhsSetup,.whilePos 197 rhsCode]
def solveText : List Text := [code,block maskSetup,.whilePos 197 maskCode]
def maskAddr (x : Ctx) := outputPtr (area x) x.a.n

structure StoredSystem (x : Ctx) (i D : ℕ) (C : Matrix (Fin x.a.n) (Fin x.a.n) ℤ) (y : Fin x.a.n → ℤ)
    (m : Memory) : Prop extends ForSolve x i D m where
  mat : ∀ l j : Fin x.a.n, m (area x+l.val*x.a.n+j.val) = C l j
  vec : ∀ l : Fin x.a.n, m (area x+x.a.n*x.a.n+l.val) = y l

private theorem rhs_away {m z : Memory} {o n t : ℕ} (fr : SameOutside (rhsCells o n) m z)
    (regs : t < 194 ∨ 202 < t) (ctl : t ≠ 256) (range : t < o ∨ o+n ≤ t) : z t = m t :=
  fr t (by simp only [rhsCells,Finset.mem_union,Finset.mem_Ico,Finset.mem_singleton]; omega)

theorem rhs_path {x : Ctx} {i T : ℕ} {m : Memory} (v c : Vec x.a.n) (live : i ≤ x.k.val)
    (mw : ∀ i j, smallPair (x.basis i j) T) (vw : ∀ j, smallPair (v j) T) (cw : ∀ j, smallPair (c j) T)
    (fit : T ≤ payloadBits x.a) (r : ForSolve x i (commonDen x.basis v c) m)
    (matrix : ∀ l j : Fin x.a.n, m (area x+l.val*x.a.n+j.val) = intMatrix (commonDen x.basis v c) x.basis l j)
    (left : Coords m (x.leftOffset i) v) (parent : Coords m (x.current i) c) :
    ∃ z j, Segments x.w rhsText m z j ∧ j ≤ 4+(19*x.a.n+3) ∧ SameOutside (rightWrites x i) m z ∧
      StoredSystem x i (commonDen x.basis v c) (intMatrix (commonDen x.basis v c) x.basis)
        (intRhs (commonDen x.basis v c) v c) z := by
  let n := x.a.n
  let D := commonDen x.basis v c
  let o := area x+n*n
  have high := workspace_room x
  change area x+4*(n*n)+2*n ≤ x.w.hi at high
  have ar : area x = x.child.ptr+1 := rfl
  have gap := x.vector_room live
  obtain ⟨base,cu,l,ri,ma,wi,ta,ls,room⟩ := page_order x i
  have low := x.base_low
  have above := x.w.above
  have child := x.child.above
  obtain ⟨u,set,fs,lp,cp,op,dim⟩ := rhsSetup_path (w := x.w) (x.leftOffset i) (x.current i) o n r.zero
    r.left r.current (Candidate.IntegerPreimage.KernelRegs.vector r.headers) r.dim (by dsimp [o]; omega) (ctl_lt x)
  have sreg (j : ℕ) (h : j < 194 ∨ 197 < j) := fs j (by simp; omega)
  have wd := physical_width x fit
  change Grid.Bounds.budget n T ≤ (x.w.env 0).width at wd
  have small := (arithmetic_room n T).2.1
  have dB := common_bound x.basis v c mw vw cw
  change D ≤ 2^(denBits n T) at dB
  have yB : ∀ j : Fin n, (intRhs D v c j).natAbs ≤ 2^(intBits n T) := (integer_bounds x.basis v c mw vw cw).2
  have dh : bits (D:ℤ) ≤ (x.w.env 0).width := (Nat.size_le_size dB).trans (Nat.size_pow.le.trans (by omega))
  obtain ⟨z,j,loop,paid,fr,rhs⟩ := rhs_loop (w := x.w) (x.leftOffset i) (x.current i) o D v c
    (by omega) (by omega) (by dsimp [o]; omega) (by dsimp only [o,n]; omega) (by dsimp only [o,n]; omega)
    (by dsimp only [o]; omega) ⟨lp,cp,op,dim,(sreg 186 (by decide)).trans r.den,
      (sreg 150 (by decide)).trans r.one,(sreg 153 (by decide)).trans r.two⟩
    (fun t => ⟨(sreg _ (by omega)).trans (left t).1,(sreg _ (by omega)).trans (left t).2⟩)
    (fun t => ⟨(sreg _ (by omega)).trans (parent t).1,(sreg _ (by omega)).trans (parent t).2⟩)
    (fun t => pair_bound (vw t) dB (small.trans wd)) (fun t => pair_bound (cw t) dB (small.trans wd)) dh
    (fun t => (Nat.size_le_size (yB t)).trans (Nat.size_pow.le.trans (by unfold intBits; omega)))
  have keep (k : ℕ) (h : k ≤ 189 ∨ 257 ≤ k ∧ k < o) : z k = m k :=
    (rhs_away fr (by omega) (by omega) (Or.inl (by dsimp only [o]; omega))).trans (sreg k (by omega))
  have ext : SameOutside (rightWrites x i) m z := by
    apply (fs.mono ?_).trans (fr.mono ?_)
    all_goals intro a ha
    all_goals simp only [rhsCells,rightWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,o] at ha ⊢
    all_goals omega
  refine ⟨z,_,.cons set (.cons loop (.nil _)),by dsimp [n] at paid ⊢; omega,ext,
    ⟨r.keep (fun k h => keep k (Or.inl (by omega))),?_,rhs⟩⟩
  intro l j
  have idx := Candidate.matrix_index l j
  change l.val*n+j.val < n*n at idx
  exact (keep _ (Or.inr ⟨by omega,by dsimp only [o,n] at *; omega⟩)).trans (matrix l j)

private theorem solve_away {x : Ctx} {m z : Memory} (fr : SameOutside (solveWrites (area x) x.a.n) m z)
    (j : ℕ) (reg : j ≤ 50 ∨ 110 ≤ j) (ctl : j ≠ 256) (lo : j < area x+x.a.n*x.a.n+x.a.n) : z j = m j :=
  fr j (by simp [solveWrites,Candidate.IntegerPreimage.gramAddr]; omega)

theorem solve_and_mask {x : Ctx} {i D F : ℕ} {m : Memory} (C : Matrix (Fin x.a.n) (Fin x.a.n) ℤ) (y : Fin x.a.n → ℤ)
    (r : StoredSystem x i D C y m) (mw : ∀ i j, (C i j).natAbs ≤ 2^F) (yw : ∀ i, (y i).natAbs ≤ 2^F)
    (fit : width x.a.n F ≤ (x.w.env 0).width) :
    ∃ z j, Segments x.w solveText m z j ∧ j ≤ charge x.a.n+2+(15*x.a.n+3) ∧ SameOutside (rightWrites x i) m z ∧
      StoredSystem x i D C y z ∧ ∀ t : Fin x.a.n, z (maskAddr x+t.val) = bit (numerators C y t) (denominator C x.a.valid.1) := by
  let n := x.a.n
  have ar : area x = x.child.ptr+1 := rfl
  have addr : maskAddr x = area x+3*(n*n)+2*n := rfl
  have room := workspace_room x
  have cap : area x+4*(n*n)+2*n ≤ x.w.hi := room
  have low := x.child.above
  have nn : n ≤ n*n := Nat.le_mul_of_pos_right _ x.a.valid.1
  obtain ⟨u,j,solve,paid,fu,factor,nums⟩ := tight_path (w := x.w) C y x.a.valid.1 (by omega : 257 ≤ area x)
    room r.headers r.mat r.vec mw yw fit
  have smallReg (k : ℕ) (reg : k ≤ 50 ∨ 149 ≤ k ∧ k ≤ 189) : u k = m k :=
    solve_away fu k (by omega) (by omega) (by omega)
  obtain ⟨s,prep,fs,ptr,count⟩ := maskSetup_path (w := x.w) (maskAddr x) n
    ((smallReg 149 (by decide)).trans r.zero) ((smallReg 48 (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.product r.headers))
    ((smallReg 40 (by decide)).trans r.dim) (by omega) (ctl_lt x)
  have old (k : ℕ) (ne : k≠194 ∧ k≠197) := fs k (by simp; omega)
  obtain ⟨z,e,loop,he,fe,out⟩ := mask_loop (w := x.w) (maskAddr x) (numerators C y) (denominator C x.a.valid.1)
    (by omega) (by omega) ptr count ((old 54 (by decide)).trans factor)
    ((old 149 (by decide)).trans (smallReg 149 (by decide) |>.trans r.zero))
    ((old 150 (by decide)).trans (smallReg 150 (by decide) |>.trans r.one))
    (fun t => (old _ (by omega)).trans (nums t)) (sign_room x.a.valid.1 C y mw yw fit)
  have keep (k : ℕ) (h : (k=4 ∨ k=5 ∨ k=7 ∨ 40 ≤ k ∧ k ≤ 50 ∨ 149 ≤ k ∧ k ≤ 189) ∨
      257 ≤ k ∧ k < area x+n*n+n) : z k = m k := by
    apply (fe k ?_).trans ((old k (by omega)).trans (solve_away fu k (by omega) (by omega) (by dsimp only [n] at *; omega)))
    simp only [maskCells,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico]; omega
  have heads : Registers n (area x) z := Candidate.IntegerPreimage.KernelRegs.mk
    ((keep 4 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.one r.headers)) ((keep 5 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.zero r.headers))
    ((keep 7 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.dim r.headers)) ((keep 43 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.matrix r.headers))
    ((keep 44 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.vector r.headers)) ((keep 45 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.gram r.headers))
    ((keep 46 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.normal r.headers)) ((keep 47 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.adj r.headers))
    ((keep 48 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.product r.headers)) ((keep 50 (by omega)).trans (Candidate.IntegerPreimage.KernelRegs.square r.headers))
  have regs : ForSolve x i D z := ⟨heads,(keep 40 (by omega)).trans r.dim,(keep 189 (by omega)).trans r.saved,
    (keep 186 (by omega)).trans r.den,(keep 149 (by omega)).trans r.zero,(keep 150 (by omega)).trans r.one,
    (keep 153 (by omega)).trans r.two,(keep 178 (by omega)).trans r.left,(keep 160 (by omega)).trans r.current,
    (keep 179 (by omega)).trans r.dest⟩
  have ext : SameOutside (rightWrites x i) m z := by
    apply (fu.mono ?_).trans ((fs.mono ?_).trans (fe.mono ?_))
    all_goals intro a ha
    all_goals simp only [solveWrites,Candidate.IntegerPreimage.gramAddr,workspaceEnd,Candidate.IntegerPreimage.areaEnd,
      maskCells,rightWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at ha ⊢
    all_goals change area x+4*(x.a.n*x.a.n)+2*x.a.n ≤ x.w.hi at cap
    all_goals dsimp only [n] at addr nn
    all_goals omega
  refine ⟨z,_,.cons solve (.cons prep (.cons loop (.nil _))),by omega,ext,⟨regs,?_,?_⟩,out⟩
  · intro l j; have idx := Candidate.matrix_index l j; apply (keep _ (Or.inr ⟨by omega,by dsimp only [n]; omega⟩)).trans (r.mat l j)
  · intro l; have := l.isLt; apply (keep _ (Or.inr ⟨by omega,by dsimp only [n]; omega⟩)).trans (r.vec l)

end LinftySVP.Layered.Main.Impl.Build.RightCore
