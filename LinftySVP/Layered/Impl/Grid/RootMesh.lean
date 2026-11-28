import LinftySVP.Layered.Impl.Grid.MeshSetup
import LinftySVP.Layered.Impl.Grid.PrepDraw
import LinftySVP.Layered.Impl.Grid.Link
import LinftySVP.Layered.Impl.Prime.BirdMath

namespace LinftySVP.Layered.Main.Impl.Grid.RootMesh
open Algorithm Structured Model Kit FasterSVP.GDD26
open ReduceBasis (addressWidth)
open private Clear.stream_eq Clear.den_eq from LinftySVP.Layered.Impl.Grid.Clear
open private Candidate.IntegerPreimage.fraction_coordinates from LinftySVP.Layered.Impl.Candidate
open private Prime.Prepare.Bird.den_size from LinftySVP.Layered.Impl.Prime.BirdMath

def writes := Gamma.Depth.writes ∪ (MeshSetup.writes ∪ {185,186,ctl})

private theorem den_stream {n} (A : RationalBasis n) {p : ℕ} {m : Memory}
    (raw : Layout.Read m p (Gamma.InputSize.fractionWords A)) :
    ∀ i (hi : i<(entries A).length), m (p+1+2*i)=((entries A)[i].den:ℤ) := by
  intro i hi
  rw [show p+1+2*i=p+i*2+1 by omega]
  exact ((Candidate.IntegerPreimage.fraction_coordinates ((Clear.stream_eq A) ▸ raw)) i hi).2

private theorem addr (r : Fin 256) : bank.address 0 r=r.val := Nat.zero_add _
local macro "mesh_step" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) [safeBlock,safeOp,writesIn,Gamma.Charge.smallBlock,
    Gamma.Charge.arithmeticFits,evalBlock,Named.Op.lower,addr,Op.instruction,Op.writeAddress,Op.eval,memoryAddresses,
    operands,Finsupp.update_apply,ite_eq_right,Int.toNat_natCast,show bits (0:ℤ)=0 from rfl, *] <;> omega)

private theorem start {w : Window} {m : Memory} {B n p : ℕ} (src : m 181=p) (count : m 179=n)
    (zero : m 10=0) (one : m 9=1) (lo : 256<p) (cap : p+n+1 ≤ w.hi) :
    let u := evalBlock MeshPass.setupBasis m
    Gamma.Charge.Steps w B (block MeshPass.setupBasis) m u 4 ∧ SameOutside {150,151,159,162} m u ∧
      u 150=(p+1:ℕ) ∧ u 151=n ∧ u 159=1 ∧ u 162=2 := by
  have pw : addressBits p ≤ (w.env 0).width := addressWidth (by omega)
  have nw : addressBits n ≤ (w.env 0).width := addressWidth (by omega)
  have ow : bits 1 ≤ (w.env 0).width := addressWidth (show 1≤w.hi by omega)
  have tw : bits 2 ≤ (w.env 0).width := addressWidth (show 2≤w.hi by omega)
  refine ⟨Gamma.Charge.Steps.block _ ?_ ?_,evalBlock_frame ?_,?_,?_,?_,?_⟩
  all_goals unfold MeshPass.setupBasis <;> mesh_step

def basisCode : Text := .seq (block MeshPass.setupBasis) MeshPass.basisLoop
def basisWrites := ({150,151,159,162}:Finset ℕ) ∪ MeshPass.basisCells

private theorem basis {w : Window} (a : Input) {m : Memory} {B : ℕ}
    (src : m 181=(w.ptr+3:ℕ)) (count : m 179=(a.n*a.n:ℕ)) (one : m 9=1) (zero : m 10=0)
    (read : Layout.Read m (w.ptr+3) (Gamma.InputSize.fractionWords a.B))
    (room : w.ptr+3+2*(a.n*a.n)+1 ≤ w.hi) (width : a.S+1 ≤ B) (fit : B ≤ (w.env 0).width) :
    ∃ u k, Gamma.Charge.Steps w B basisCode m u k ∧ k ≤ (a.n*a.n)*(12*B+13)+7 ∧
      SameOutside basisWrites m u ∧ u 159=(Mesh.colsDen (entries a.B) 1:ℕ) := by
  let qs := entries a.B
  have len : qs.length=a.n*a.n := by simp [qs,entries,List.length_flatten,List.map_ofFn,Function.comp_def]
  have high := w.above
  obtain ⟨setup,fr,p,n,val,two⟩ := start (w := w) (B := B) src count zero one (by omega) (by omega)
  let z := evalBlock MeshPass.setupBasis m
  have stream : MeshPass.DenStream z (w.ptr+3+1) 1 qs :=
    ⟨(fr 9 (by decide)).trans one,(fr 10 (by decide)).trans zero,two,p,len ▸ n,val,fun i hi =>
      (fr _ (by simp; omega)).trans ((den_stream a.B read) i hi)⟩
  have exactDen : (qs.map Rat.den).prod = Prime.Prepare.denominator a.B := Clear.den_eq a.B
  have K : (qs.map Rat.den).prod.size ≤ B := exactDen.symm ▸ (Prime.Prepare.Bird.den_size a).trans width
  obtain ⟨u,k,path,hk,frame,out⟩ := MeshPass.basis_run K fit qs 1 _ z (by decide) (by omega)
    (by rw [len]; omega) (by simp) stream
  exact ⟨_,_,setup.seq path,by rw [len] at hk; omega,(fr.mono Finset.subset_union_left).trans
    (frame.mono Finset.subset_union_right),out⟩

private theorem endMesh {w : Window} {B D : ℕ} {m : Memory} (inWord : m 159=D) (zero : m 10=0)
    (room : 256 < w.hi) (word : D.size ≤ (w.env 0).width) :
    let u := evalBlock MeshPass.finish m
    Gamma.Charge.Steps w B (block MeshPass.finish) m u 2 ∧ SameOutside {185,186} m u ∧ u 185=D ∧ u 186=1 := by
  have wD : addressBits D ≤ (w.env 0).width := word
  have w1 : bits 1 ≤ (w.env 0).width := addressWidth (show 1 ≤ w.hi by omega)
  refine ⟨Gamma.Charge.Steps.block _ ?_ ?_,evalBlock_frame ?_,?_,?_⟩
  all_goals unfold MeshPass.finish <;> mesh_step

private theorem grouping : Link.Equiv (.seq basisCode (.seq Gamma.Depth.code
    (.seq (block MeshPass.setupWidths) (.seq MeshPass.widths (block MeshPass.finish))))) MeshPass.code := by
  intro pc
  simp only [basisCode,MeshPass.code,Link.fragment_seq,Link.size_seq,List.append_assoc,Nat.add_assoc]

def fuel (a : Input) :=
  (a.n*a.n)*(12*Bounds.budget a.n (payloadBits a)+13)+7+
  (7*computedDepth a.n+16)+(MeshPass.setupWidths.length+
    ((computedDepth a.n+1)*(12*Bounds.budget a.n (payloadBits a)+13)+3)+2)

theorem run {r : Reduction} (a : Input) (g : Model.Gamma a.n) (ell : ℚ)
    (he : ell ∈ scaleGrid a.B a.valid.1) (hg : ReducedAt r a ell g) (ok : (Request.root (a := a) g ell).widthOK)
    (w : Window) (hw : stdWidth a ≤ w.width) (m : Memory)
    (p : PacketData w (Layout.payload a.B .root (rootData a.B g ell)) m)
    (h : Headers.Fields (a := a) (mode := .root) (d := rootData a.B g ell) w m)
    (one : m 9=1) (zero : m 10=0) (dim : m 5=a.n) :
    ∃ u k, Gamma.Charge.Steps w (Gamma.Preparation.width a) MeshPass.code m u k ∧ k ≤ fuel a ∧
      SameOutside writes m u ∧ u 185=((mesh a.B g.p ell).den:ℤ) ∧ u 186=(mesh a.B g.p ell).num := by
  let d := rootData a.B g ell
  let B := Bounds.budget a.n (payloadBits a)
  let W := Gamma.Preparation.width a
  have small : B ≤ W := (Bounds.budget_fits a).trans (Nat.le_mul_of_pos_left _ (by decide : 0<4))
  have fit := Gamma.Preparation.width_fits a hw
  have en := small.trans fit
  have pos := scaleGrid_positive a.B a.valid.1 a.valid.2 he
  have pr := modulus_ge_two hg
  have w5 : 5 ≤ B := by unfold B Bounds.budget; ring_nf; omega
  have half : a.S ≤ payloadBits a := by unfold payloadBits bootstrapBits; omega
  have bSize : a.S+1 ≤ B := by unfold B Bounds.budget; ring_nf; omega
  have shape := Layout.read a.B d p
  have cap := (Headers.geometry p).1.trans p.room
  have high := w.above
  have src : w.ptr+3+2*(a.n*a.n)+1 ≤ w.hi := by
    unfold Layout.scaleBase Layout.matrixBase Layout.gammaBase at cap; rw [Nat.mul_assoc 2 a.n a.n] at cap; omega
  have above : 256 < w.hi := by omega
  obtain ⟨v,i,first,fi,fv,den⟩ := basis a h.original h.square one zero shape.original src bSize en
  have low (j : ℕ) (notMem : j∉basisWrites) := fv j notMem
  obtain ⟨t,depth,fd,index⟩ := Gamma.Depth.run a.valid.1 ((low 5 (by decide)).trans dim) ((low 9 (by decide)).trans one)
    above (Gamma.Preparation.scalar_bounds a).2.2.2 fit
  let F := basisWrites ∪ Gamma.Depth.writes
  have frame : SameOutside F m t := (fv.mono Finset.subset_union_left).trans (fd.mono Finset.subset_union_right)
  have same (j : ℕ) (h : j∉F) := frame j h
  have large (i : ℕ) (hi : 256 < i) := same i (by simp [F,basisWrites,MeshPass.basisCells,Gamma.Depth.writes,show ctl=256 from rfl]; omega)
  let pa := Layout.gammaBase w a.n
  let ea := Layout.scaleBase w a.n
  have paLo : 256 < pa := by dsimp [pa,Layout.gammaBase]; omega
  have eaLo : pa < ea := by dsimp [pa,ea,Layout.scaleBase,Layout.matrixBase]; omega
  have eaCap : ea+2 ≤ w.hi := cap
  let D0 := Mesh.colsDen (entries a.B) 1
  have denp : 0 < D0 := by unfold D0; rw [Mesh.basis_lcm]; exact denLcm_pos a.B
  have prep : MeshSetup.Entry a.n g.p D0 (computedDepth a.n) pa ea ell t :=
    ⟨(same 9 (by decide)).trans one,(same 10 (by decide)).trans zero,(same 178 (by decide)).trans h.dim,
      (same 179 (by decide)).trans h.square,(same 182 (by decide)).trans h.modulus,(same 184 (by decide)).trans h.scale,
      (fd 159 (by decide)).trans den,index,(large pa paLo).trans shape.modulus,
      (large ea (by omega)).trans (shape.scale 0 (by simp [wordsQ])),
      (large (ea+1) (by omega)).trans (shape.scale 1 (by simp [wordsQ]))⟩
  have bounds := MeshRange.reached he hg ok
  have sizes := bounds
  change _ ∧ _ ∧ _ ∧ _ at sizes
  have dw : (computedDepth a.n).size ≤ B :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans ((computedDepth_le_searchBound _).trans (by unfold depthSearchBound B Bounds.budget; ring_nf; omega))
  have ellW : ell.num.natAbs.size ≤ B := (ok ell.num (List.mem_append_right _ (by simp [wordsQ]))).trans (by
    unfold B Bounds.budget; ring_nf; omega)
  obtain ⟨setup,sf,st⟩ := MeshSetup.run prep paLo (by omega) (by omega) (by omega) a.valid.1 (by omega) denp pos
    w5 en dw ellW sizes.2.2.1
  have denPos : 0<Mesh.firstDen a.n ell := Nat.mul_pos (pow_pos a.valid.1 _) ell.den_pos
  have count : (computedDepth a.n+1).size ≤ B :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by have := computedDepth_le_searchBound a.n; unfold depthSearchBound at this; unfold B Bounds.budget; ring_nf at this ⊢; omega)
  obtain ⟨u,j,loop,fee,fl,ans⟩ := MeshPass.widths_run above en w5 _ _ _ _ _ st denPos count bounds
  rw [show MeshSetup.common a.n g.p D0 ell=MeshRange.seed a.B g.p ell from rfl,MeshRange.seed_product] at ans
  have zero' := (fl 10 (by decide)).trans ((sf 10 (by decide)).trans ((same 10 (by decide)).trans zero))
  obtain ⟨last,fe,mD,unit⟩ := endMesh (B := W) ans zero' above ((Domain.root_mesh_size he hg).trans (by
    have : payloadBits a ≤ stdWidth a := payload_fits_word a
    exact (this.trans hw).trans (by simp [Window.env]; omega)))
  have md := Mesh.packet a.B g.p ell a.valid.1 (by omega) pos
  have parts : (mesh a.B g.p ell).num=1 ∧ ((mesh a.B g.p ell).den:ℤ)=Mesh.denominator a.B g.p ell := by simpa [wordsQ] using md
  have fr₁ : F ⊆ writes := by unfold F; decide
  have fr₂ : MeshPass.widthCells ⊆ writes := by decide
  have fr₃ : MeshSetup.writes ⊆ writes := Finset.subset_union_left.trans Finset.subset_union_right
  have fr₄ : ({185,186}:Finset ℕ) ⊆ writes := by intro k hk; simp [writes] at hk ⊢; omega
  refine ⟨_,_,Link.charged grouping ((PrepDraw.charged_mono first small).seq
    (depth.seq ((PrepDraw.charged_mono setup small).seq ((PrepDraw.charged_mono loop small).seq last)))),?_,
    (((frame.mono fr₁).trans (sf.mono fr₃)).trans (fl.mono fr₂)).trans (fe.mono fr₄),mD.trans parts.2.symm,unit.trans parts.1.symm⟩
  unfold fuel; change i ≤ (a.n*a.n)*(12*B+13)+7 at fi
  change j ≤ (computedDepth a.n+1)*(12*B+13)+3 at fee
  change _ ≤ (a.n*a.n)*(12*B+13)+7+(7*computedDepth a.n+16)+(MeshPass.setupWidths.length+((computedDepth a.n+1)*(12*B+13)+3)+2)
  omega

end LinftySVP.Layered.Main.Impl.Grid.RootMesh
