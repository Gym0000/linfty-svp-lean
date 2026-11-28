import LinftySVP.Layered.Impl.Parameters.InverseInput
import LinftySVP.Layered.Impl.Leaf.InverseRoot

/-! Compute the signed determinant once, then every canonical inverse entry.
The six words between the original basis and the integer buffers survive all
the determinant calls, including the saved window top. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Parameters.InverseMatrix
open Algorithm Structured Model Kit Leaf Prime.Prepare ReduceBasis
open Prime.Prepare.Bird (magnitude outerRegs workSet passMax)
open InverseInput (workspace spill output)
open private init init_path latch latch_path from LinftySVP.Layered.Impl.Leaf.InverseRoot
open private copyRegs targetCells from LinftySVP.Layered.Impl.Prime.MatrixCopy

def buffers : Text := .seq (block init) (.seq InverseCopy.code (.seq SignedDet.code (block latch)))
def code : Text := .seq InverseInput.code (.seq buffers InverseTable.code)

def writes (w : Window) (n : ℕ) :=
  Finset.range 258 ∪ Finset.Ico (spill w n+6) (output w n+2*(n*n))

private theorem copy_subset {w n} (x : InversePass.Workspace w n) :
    InverseCopy.writes x.spill n ⊆ Finset.range 258 ∪ cellRange (x.spill+6) (3*(n*n)) := by
  intro i hi
  simp only [InverseCopy.writes,targetCells,cellRange,Finset.mem_union,Finset.mem_Ico] at hi ⊢
  rcases hi with h|h|h|h
  · exact Or.inl ((by decide : InverseCopy.bankWrites ⊆ Finset.range 258) h)
  · exact Or.inl ((by decide : copyRegs ⊆ Finset.range 258) h)
  · exact Or.inr (by omega)
  · exact Or.inr (by omega)

private theorem det_subset {w n} (x : InversePass.Workspace w n) :
    SignedDet.writes x.integer ⊆ Finset.range 258 ∪ cellRange (x.spill+6) (3*(n*n)) := by
  intro i hi
  simp only [SignedDet.writes,workSet,cellRange,InversePass.Workspace.integer,InverseCopy.layout,
    Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Ico] at hi
  rcases hi with (h|h|h)|h|h
  · exact Finset.mem_union_left _ ((by decide : outerRegs ⊆ Finset.range 258) h)
  · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  · subst i; exact Finset.mem_union_left _ (by decide)
  · subst i; exact Finset.mem_union_left _ (by decide)

private theorem buffer_path (a : Input) {w : Window} {m : Memory} (x : InversePass.Workspace w a.n)
    (eqSrc : x.source = w.ptr+2) (eqSpill : x.spill = spill w a.n)
    (layout : x.output = x.spill+6+3*(a.n*a.n)) (ready : InverseInput.Ready a w m)
    (fit : stdWidth a ≤ w.width) :
    ∃ u k, Steps w buffers m u k ∧ k ≤ 34+14*(a.n*a.n)+(a.n-1)*(passMax a.n+3) ∧
      SameOutside (Finset.range 258 ∪ cellRange (x.spill+6) (3*(a.n*a.n))) m u ∧ InversePass.Entry x a.B u := by
  have lo := x.sourceLow
  have before := x.sourceEnd
  have after := x.outputEnd
  have high : x.spill+6+3*(a.n*a.n) ≤ w.hi := by omega
  have room : 256 < w.hi := by omega
  have dim := ready.dim
  have sp : m 25 = x.spill := eqSpill ▸ ready.scratch
  have data : readWordsAt m x.source (pairs (entries a.B)) := eqSrc ▸ ready.original
  let v := evalBlock init m
  obtain ⟨run,fr,two,ptr⟩ := init_path (p := x.spill) (n := a.n) dim sp (by omega) high
  have regs (r : ℕ) (h : r ∉ ({4,166,167} : Finset ℕ)) : v r = m r := fr r h
  have vd := (regs 27 (by decide)).trans dim
  have vs := (regs 110 (by decide)).trans (eqSrc ▸ ready.source)
  have vp := (regs 25 (by decide)).trans sp
  have vD := (regs 66 (by decide)).trans ready.product
  have original := data.keep fr lo (by decide)
  obtain ⟨budget,mag⟩ := Parameters.InverseBounds.ready a fit
  have denW := budget.den.trans (by have := budget.limit; omega : _ ≤ (w.env 0).width)
  obtain ⟨t,copied,tf,mat⟩ := InverseCopy.path (p := x.spill) vd vs vp vD original lo (by omega) high denW budget.source
  have keepC (r : ℕ) (small : r < 258) (allowed : r ∉ InverseCopy.bankWrites ∪ copyRegs) : t r = v r := by
    apply tf
    simp only [Finset.mem_union,not_or] at allowed
    simp only [InverseCopy.writes,targetCells,cellRange,Finset.mem_union,Finset.mem_Ico,not_or]
    exact ⟨allowed.1,allowed.2,by omega,by omega⟩
  obtain ⟨z,j,det,jb,zf,hdet⟩ := SignedDet.path x.integer t (InverseCopy.table_length a.B)
    a.valid.1 budget.unit mag budget.envelope mat ((keepC 4 (by decide) (by decide)).trans two)
  rw [InverseCopy.matrix] at hdet
  have keepZ (r : ℕ) (small : r < 258) (safe : r ∉ outerRegs) (away : r ≠ 63 ∧ r ≠ 64) : z r = t r := by
    apply zf
    simp [SignedDet.writes,workSet,cellRange,safe,away.1,away.2,InversePass.Workspace.integer,InverseCopy.layout]
    omega
  obtain ⟨last,lf,hd⟩ := latch_path hdet ((keepZ 5 (by decide) (by decide) (by decide)).trans mat.zero)
    (budget.original.trans (by have := budget.limit; omega)) room
  let u := evalBlock latch z
  have keep (r : ℕ) (small : r < 258) (a : r ∉ InverseCopy.bankWrites ∪ copyRegs)
      (b : r ∉ outerRegs) (c : r ≠ 63 ∧ r ≠ 64) (d : r ≠ 159) : u r = v r :=
    ((lf r (by simpa using d)).trans (keepZ r small b c)).trans (keepC r small a)
  have small {d : Finset ℕ} (sub : d ⊆ Finset.range 258) :
      d ⊆ Finset.range 258 ∪ cellRange (x.spill+6) (3*(a.n*a.n)) := sub.trans Finset.subset_union_left
  have frame := (((fr.mono (small (by decide))).trans (tf.mono (copy_subset x))).trans
    (zf.mono (det_subset x))).trans (lf.mono (small (by decide)))
  refine ⟨_,_,run.seq (copied.seq (det.seq last)),by omega,frame,
    (keep 27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans vd,
    (keep 110 (by decide) (by decide) (by decide) (by decide) (by decide)).trans vs,
    (keep 25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans vp,
    (keep 66 (by decide) (by decide) (by decide) (by decide) (by decide)).trans vD,hd,
    (keep 167 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (layout ▸ ptr),
    (keep 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans two,?_⟩
  intro i hi
  have len : (pairs (entries a.B)).length = 2*(a.n*a.n) := (pairs_length _).trans (congrArg (2*·) (entries_length _))
  exact (frame _ (by simp [cellRange]; omega)).trans (data i hi)

def fuel (n S : ℕ) :=
  8+(8*(n*n)+3+7)+(34+14*(n*n)+(n-1)*(passMax n+3))+
    (5+n*n*(InverseTable.cellBound n (Parameters.InverseBounds.detBits n S)+3))

structure Result (a : Input) (w : Window) (m : Memory) : Prop where
  matrix : readWordsAt m (w.ptr+1) (wordsB a.B)
  top : m (spill w a.n) = w.hi
  inverse : ∀ i j : Fin a.n,
    Rational.Pair m (output w a.n+2*(i.val*a.n+j.val)) (rationalInverse a.B i j)

end LinftySVP.Layered.Main.Impl.Parameters.InverseMatrix
