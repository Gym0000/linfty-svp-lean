import LinftySVP.Layered.Impl.ReduceBasis.MVExactGlueHistory

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideSteps SlideMemory
open ConditionBank (code)
open FasterSVP.GDD26 (intMatrixRat)

theorem glueInputs {m d} (p : ℕ) (B : Mat m d) (hp : 257<p) (ad : SlideOracleV2.Admissible B)
    {w : Window} (fit : (reserveStar.budget p B).fits w) :
    let l := visitExit p B d (reserveTop p B)
    let s := conditioner B
    WindowRun w (code ConditionProgram.exactInputs) (prefixOutput p B d l)
      (fun u => Mapped.Input B s l.cursor (p+2*m*d+96) (exitFrame l m d) l.directory s.calls.length u ∧
        DirectoryBelow (exitFrame l m d) l.directory s.calls u) := by
  intro l s
  let f := p+2*m*d
  let c := l.cursor
  let q := exitFrame l m d
  let U := width (intMatrixRat s.out)
  let W := width B+U
  have origin : p+2*(m*d)=f := by dsimp [f]; ring
  have sep : f+96+2*(d*d)≤c := visit_separation p B (reserveTop p B)
  have dirMin : f+96+2*(d*d) ≤ l.directory := (visitLayouts_ok B f (min d d) (Nat.min_le_left ..)).cursor
  have dirEnd : l.directory+5*s.calls.length=c := rfl
  have qq : q=c+2*(m*d) := rfl
  have roomy : q+reserveSlice m d (width B) ≤ w.hi := (reserve_exit_room p B ad hp).trans fit.1
  have slice := reserve_local_cells m d (width B)
  have localGeom : 1+m+d+30*(m+d+2)^2 ≤ 1024*(m+d+2)^4 := by ring_nf; omega
  have ll := SlideInstall.lllEnd (n := m+d) q (by omega : m ≤ m+d) (by omega : d ≤ m+d)
  have cap : LLL.limit q m d < w.hi := by omega
  have wide : reserveWords m d (width B)+_+2 ≤ (w.env 0).width := fit.2
  have raw : 1+d*(2*W+1)+width (applyChange B s.out)+width B+U+_+d+2 ≤ reserveWords m d (width B) := glueOperandWidths B ad
  have Wle (x : ℕ) (hx : x ≤ reserveWords m d (width B)) : x ≤ (w.env 0).width := by omega
  have widthB : (width B).size ≤ (w.env 0).width := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have front := glueInputFront w B s f p l.directory c hp origin sep (by omega) (by omega) ad.positive cap
    (C5.Widths.entry_of_width B (show width B ≤ W from Nat.le_add_right ..))
    (C5.Widths.entry_of_width (intMatrixRat s.out) (show U ≤ W from Nat.le_add_left ..))
    (by omega) widthB (C5.Widths.entry_of_width _ (by omega))
  apply gluePost (uniformPaid (exact_inputs_uniform B s f p l.directory c hp origin sep (by omega)))
  intro u pre
  obtain ⟨v,k,first,_,fr,out⟩ := front u pre.1
  simp only [frontStored,known_cons,known_nil,and_true,reg,field,scalar_holds,Nat.add_zero] at out
  obtain ⟨parentPtr,widthPtr,upPtr,dirPtr,count,rows,dim,source,cursor,ops,peak,_⟩ := out
  have stored : HeaderStored B s f c (f+96) q l.directory v :=
    ⟨parentPtr,widthPtr,upPtr,dirPtr,count,rows,dim,source,cursor,ops,peak⟩
  have hist : DirectoryBelow q l.directory s.calls v := DirectoryBelow.enlarge (pre.2 v (by
    intro i low high
    apply fr
    change f+96 ≤ i at low
    change i<c at high
    simp [frontWrites,numericalBank,Face.bankArea]; omega)) (by omega)
  obtain ⟨work,op,pk⟩ := reserve_prefix_counters B ad d le_rfl
  obtain ⟨z,j,last⟩ := glueInputEnd w B s f c (f+96) q l.directory (by (dsimp [f]; omega)) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    widthB (Wle _ op) (Wle _ pk) (Wle _ work) v ⟨stored,hist⟩
  exact ⟨z,_,Grid.Link.steps exact_inputs_regroup (first.seq last)⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
