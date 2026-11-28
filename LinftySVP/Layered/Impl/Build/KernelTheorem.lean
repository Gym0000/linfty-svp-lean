import LinftySVP.Layered.Impl.Build.RawCoset
import LinftySVP.Layered.Impl.Build.VectorSolve
import LinftySVP.Layered.Impl.Build.OffsetWidths
import LinftySVP.Layered.Impl.Build.Linked

/-! The fixed right-vector code from its real packet to the canonical next
offset. The three phases share the same denominator and integer system. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.RightCore
open Algorithm Structured Model Kit
open private Controller.finishCoordinate from LinftySVP.Layered.Impl.Build.RightWire
open private Candidate.vec_fraction Candidate.fractionWords Candidate.fractionWords_get Candidate.IntegerPreimage.areaEnd Candidate.IntegerPreimage.KernelRegs.matrix Candidate.IntegerPreimage.KernelRegs.vector Candidate.IntegerPreimage.KernelRegs.product
  from LinftySVP.Layered.Impl.Candidate

def outputText : List Text := [block outputSetup,.whilePos 197 Controller.finishCoordinate]

private theorem stored_of_coords {n p} {u : Memory} (v : Vec n) (data : Coords u p v) : Stored u p (wordsV v) := by
  intro j hj
  have len := vector_length v
  let i : Fin n := ⟨j/2,by omega⟩
  have rep := Candidate.fractionWords_get (List.ofFn v) i.val (by simpa using i.isLt)
  simp only [List.getElem_ofFn] at rep
  by_cases left : j=2*i.val
  · have atWord := (data i).1.trans rep.1.symm
    exact (congrArg (fun t => u (p+t)) left).trans (atWord.trans
      (getElem_congr (Candidate.vec_fraction v).symm left.symm _))
  · have e : j = 2*i.val+1 := by dsimp only [i] at left ⊢; omega
    have atWord := (data i).2.trans rep.2.symm
    exact (congrArg (fun t => u t) (show p+j=p+2*i.val+1 by omega)).trans
      (atWord.trans (getElem_congr (Candidate.vec_fraction v).symm e.symm _))

private theorem output_path {x : Ctx} {i T : ℕ} {m : Memory} (v c : Vec x.a.n)
    {k : ℕ} (node : NodeAt x.r x.a x.d k c)
    (sup : Except.ok v ∈ (shift x.a.S x.d).value.support) (live : i ≤ x.k.val)
    (mw : ∀ i j, smallPair (x.basis i j) T) (vw : ∀ j, smallPair (v j) T) (cw : ∀ j, smallPair (c j) T)
    (fit : T ≤ payloadBits x.a)
    (r : StoredSystem x i (commonDen x.basis v c) (intMatrix (commonDen x.basis v c) x.basis)
      (intRhs (commonDen x.basis v c) v c) m)
    (maskRead : ∀ t : Fin x.a.n, let D := commonDen x.basis v c; let C := intMatrix D x.basis
      m (maskAddr x+t.val) = bit (numerators C (intRhs D v c) t) (denominator C x.a.valid.1)) :
    ∃ u j, Segments x.w outputText m u j ∧ j ≤ 4+(x.a.n*(rowCount x.a.n (outBound x.a.n T)+3)+3) ∧
      SameOutside (rightWrites x i) m u ∧ Stored u (x.rightOffset i) (wordsV (reduceCoset x.basis (v-c))) := by
  let n := x.a.n
  let D := commonDen x.basis v c
  let C := intMatrix D x.basis
  let y := intRhs D v c
  let mask (j : Fin n) : ℤ := bit (numerators C y j) (denominator C x.a.valid.1)
  let K := outBound n T
  let F := intBits n T
  let dest := x.rightOffset i
  have ar : area x = x.child.ptr+1 := rfl
  have ptr : maskAddr x = area x+3*(n*n)+2*n := rfl
  have max := workspace_room x
  change area x+4*(n*n)+2*n ≤ x.w.hi at max
  have nn : n ≤ n*n := Nat.le_mul_of_pos_right _ x.a.valid.1
  obtain ⟨bd,cu,l,ri,ma,wi,ta,ls,vr⟩ := page_order x i
  have gap := x.vector_room live
  have base := x.base_low
  have above := x.w.above
  have wk : K.size ≤ (x.w.env 0).width := (arithmetic_room n T).2.2.2.trans (physical_width x fit)
  have fits : F+n+2 ≤ (x.w.env 0).width := by simpa only [K,outBound,Nat.size_pow,F] using wk
  obtain ⟨cm,cy⟩ := integer_bounds x.basis v c mw vw cw
  have bitsOK (j : Fin n) : mask j = 0 ∨ mask j = 1 := by unfold mask bit; split <;> simp
  have bounds : RowBounds x.w C y mask K := rows_bound C y mask cm cy bitsOK fits
  have dK : D ≤ K := (common_bound x.basis v c mw vw cw).trans
    (Nat.pow_le_pow_right (by decide) (show denBits n T ≤ intBits n T+n+1 by unfold intBits; omega))
  obtain ⟨a,set,fa,src,vec,write,dim⟩ := outputSetup_path (w := x.w) (area x) (area x+n*n) dest n r.zero
    (Candidate.IntegerPreimage.KernelRegs.matrix r.headers) (Candidate.IntegerPreimage.KernelRegs.vector r.headers) r.dest r.dim (by dsimp only [dest,n] at *; omega) (ctl_lt x)
  have keep (j : ℕ) (h : j≠194 ∧ j≠195 ∧ j≠185 ∧ j≠197) := fa j (by simp; omega)
  obtain ⟨u,j,loop,paid,fr,data⟩ := coordinates_loop (w := x.w) (area x) (area x+n*n) (maskAddr x) dest D K C y mask
    (reduceCoset x.basis (v-c)) (common_pos _ _ _) (by dsimp [dest]; omega)
    (by dsimp only [dest,n] at *; omega) (by dsimp only [n] at *; omega) bounds dK wk (right_rat_raw node sup) src vec
    ((keep 48 (by decide)).trans (Candidate.IntegerPreimage.KernelRegs.product r.headers)) write dim ((keep 189 (by decide)).trans r.saved)
    ((keep 186 (by decide)).trans r.den) ((keep 149 (by decide)).trans r.zero) ((keep 150 (by decide)).trans r.one)
    (fun l j => (keep _ (by omega)).trans (r.mat l j)) (fun l => (keep _ (by omega)).trans (r.vec l))
    (fun l => (keep _ (by omega)).trans (maskRead l))
  have total : SameOutside (rightWrites x i) m u := by
    apply (fa.mono ?_).trans (fr.mono ?_)
    all_goals intro h hh
    all_goals simp only [rightWrites,rowWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico,dest,n] at hh ⊢
    all_goals omega
  exact ⟨u,_,.cons set (.cons loop (.nil _)),by dsimp only [K,n] at paid; omega,total,stored_of_coords _ data⟩

/-- A uniform numerical execution for one supported sample. T can be chosen
from the raw entry and return widths even when the selector lacks a semantic specification. -/
theorem vector_run (x : Ctx) (σ : Node x.a.n) (v : Vec x.a.n) (T : ℕ) (good : σ.Good x)
    (sup : Except.ok v ∈ (shift x.a.S x.d).value.support) (mw : ∀ i j, smallPair (x.basis i j) T)
    (vw : ∀ j, smallPair (v j) T) (cw : ∀ j, smallPair (σ.c j) T) (width : T ≤ payloadBits x.a) :
    VectorRun x σ v (budget x.a.n T) := by
  intro m regs base raw parent sample
  let n := x.a.n
  let D := commonDen x.basis v σ.c
  let C := intMatrix D x.basis
  let y := intRhs D v σ.c
  have dep := good.depth
  have live : σ.ctx.length ≤ x.k.val := by omega
  obtain ⟨a,j,first,pj,fa,r,mat,lv,rc⟩ := front_path (T := T) v σ.c live regs base raw parent sample mw vw cw width
  obtain ⟨b,h,second,ph,fb,sys⟩ := rhs_path v σ.c live mw vw cw width r mat lv rc
  have hfw := (arithmetic_room n T).2.2.1.trans (physical_width x width)
  obtain ⟨cm,cy⟩ := integer_bounds x.basis v σ.c mw vw cw
  obtain ⟨c,e,third,pe,fc,post,mask⟩ := solve_and_mask C y sys cm cy hfw
  obtain ⟨u,l,fourth,pl,fu,result⟩ := output_path v σ.c good.node sup live mw vw cw width post mask
  have run := ((first.append second).append third).append fourth
  refine ⟨u,j+h+e+l,run.steps,?_,fa.trans (fb.trans (fc.trans fu)),result⟩
  unfold budget
  change _ ≤ 18+(7*(n*n+2*n)+15)+1+(12*(n*n)+6)+4+(19*n+3)+charge n+2+(15*n+3)+4+
    (n*(rowCount n (outBound n T)+3)+3)
  dsimp only [n] at *; omega

theorem kernel (x : Ctx) (spec : ReductionSpec x.r) : RightKernel x := by
  intro σ v m good fresh sup regs base payload parent sample
  have vw := sharp_offset spec (offset_good x σ good fresh v sup).node
  obtain ⟨u,j,path,cost,fr,out⟩ := vector_run x σ v (Grid.Sharp.width x.a) good sup (sharp_matrix spec good)
    vw (sharp_offset spec good.node) (Grid.Sharp.fits_payload x.a) m regs base payload parent sample
  exact ⟨u,j,path,cost.trans (RightCore.paid x),fr,out⟩

end LinftySVP.Layered.Main.Impl.Build.RightCore
