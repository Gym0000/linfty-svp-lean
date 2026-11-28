import LinftySVP.Layered.Impl.Build.ClearSystem
import LinftySVP.Layered.Impl.Build.PushKernel

/-! The reduced matrix starts after the original matrix, prime, n lifts, and
reduced matrix header. The solve workspace starts immediately after the child header. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Build.RightCore
open Algorithm Structured Model Kit Merge.Words
open Implementation.MatrixParsing (matrixValues matrixValues_length)
open private Candidate.fractionWords Candidate.fractionWords_length Candidate.basis_fraction
  Candidate.IntegerPreimage.fraction_coordinates Candidate.IntegerPreimage.KernelRegs.mk
  Candidate.IntegerPreimage.gramAddr Candidate.IntegerPreimage.normalAddr
  Candidate.IntegerPreimage.adjAddr Candidate.IntegerPreimage.productAddr Candidate.IntegerPreimage.areaEnd
  from LinftySVP.Layered.Impl.Candidate
open private stored_parts from LinftySVP.Layered.Impl.Build.StartFrame

def matrixPtr (x : Ctx) := x.w.ptr+2*(x.a.n*x.a.n)+x.a.n+4
def area (x : Ctx) := x.child.ptr+1

theorem original_matrix {x : Ctx} {m : Memory} (raw : Stored m (x.w.ptr+1) x.payload) :
    Pairs m (matrixPtr x) (matrixValues x.basis) := by
  let pre := wordsB x.a.B ++ [((x.d.gamma.p:ℕ):ℤ)] ++ List.ofFn (fun i => ((x.d.gamma.u i:ℕ):ℤ)) ++ [(x.a.n:ℤ)]
  let tail := wordsQ x.d.ell ++ wordsQ x.d.delta ++ [(x.k.val:ℤ)] ++ wordsV x.c
  have shape : x.payload = pre ++ Candidate.fractionWords (matrixValues x.basis) ++ tail := by
    simp only [Ctx.payload_eq,Ctx.common,gridWords,gammaWords,pre,tail,Candidate.basis_fraction,
      List.append_assoc,List.cons_append,List.nil_append,Ctx.basis]
  rw [shape,List.append_assoc] at raw
  obtain ⟨_,rest⟩ := stored_parts raw
  have ptr : x.w.ptr+1+pre.length = matrixPtr x := by
    simp only [pre,Candidate.basis_fraction,List.length_cons,Candidate.fractionWords_length,matrixValues_length,
      List.length_append,List.length_nil,List.length_ofFn,matrixPtr]; omega
  exact Candidate.IntegerPreimage.fraction_coordinates (ptr ▸ (stored_parts rest).1)

theorem workspace_room (x : Ctx) : workspaceEnd x.a.n (area x) ≤ x.w.hi := by
  have pr := x.child_room
  have size := packet_capacity x.a.n x.a.S
  change _ ≤ x.stride at size
  change x.child.ptr+1+4*(x.a.n*x.a.n)+2*x.a.n ≤ _
  unfold packetPadding at size; omega

theorem matrix_room (x : Ctx) : matrixPtr x+2*(x.a.n*x.a.n) ≤ x.base := by
  have len := x.original_length
  unfold Ctx.base matrixPtr; rw [Ctx.common_length] at len; omega

def layoutOps : Ops := [.const 4 1,.const 5 0,.const 6 2,Controller.copy 189 40,Controller.copy 7 40,.mul 50 40 40,
  .mul 187 50 153,.add 187 187 40,.const 188 4,.add 187 187 188,.add 187 187 0,
  .add 43 159 150,.add 44 43 50,.add 45 44 40,.add 46 45 50,.add 47 46 40,
  .add 48 47 50,.const 49 1]
def layoutCells : Finset ℕ := Finset.Ico 3 51 ∪ Finset.Ico 187 190

private theorem layout {w : Window} {m : Memory} (p cp n : ℕ) (base : m 0 = p) (child : m 159 = cp)
    (dim : m 40 = n) (zero : m 149 = 0) (one : m 150 = 1) (two : m 153 = 2)
    (lo : 257 ≤ p) (srcRoom : p+2*(n*n)+n+4 ≤ w.hi) (room : cp+1+4*(n*n)+2*n ≤ w.hi) :
    ∃ u, Steps w (block layoutOps) m u 18 ∧ SameOutside layoutCells m u ∧ Registers n (cp+1) u ∧
      u 6 = 2 ∧ u 49 = 1 ∧ u 187 = (p+2*(n*n)+n+4 : ℕ) ∧ u 189 = n ∧ u 40 = n := by
  let b := cp+1
  let nn := n*n
  let tr : List Instruction := [.lit 4 1,.lit 5 0,.lit 6 2,.add 189 40 149 n 0,.add 7 40 149 n 0,
    .mul 50 40 40 n n,.mul 187 50 153 nn 2,.add 187 187 40 (nn*2) n,.lit 188 4,
    .add 187 187 188 (nn*2+n) 4,.add 187 187 0 (nn*2+n+4) p,.add 43 159 150 cp 1,
    .add 44 43 50 b nn,.add 45 44 40 (b+nn) n,.add 46 45 50 (b+nn+n) nn,
    .add 47 46 40 (b+nn+n+nn) n,.add 48 47 50 (b+nn+n+nn+n) nn,.lit 49 1]
  have ok : PageTrace.check w layoutCells tr (PageTrace.initial m) := by
    simp [tr,b,nn,layoutCells,PageTrace.check,PageTrace.legal,PageTrace.advance,PageTrace.destReg,PageTrace.initial,
      Instruction.dest,Instruction.value,base,child,dim,zero,one,two] <;> (repeat' apply And.intro) <;> omega
  obtain ⟨run,fr,out⟩ := PageTrace.run (by change 256 < _; omega) ok
  let u := evalBlock layoutOps m
  change PageTrace.Agrees u (PageTrace.result tr (PageTrace.initial m)) at out
  have h46 : u 46 = ((b+nn+n+nn : ℕ):ℤ) := out.1 46
  have h47 : u 47 = ((b+nn+n+nn+n : ℕ):ℤ) := out.1 47
  have h48 : u 48 = ((b+nn+n+nn+n+nn : ℕ):ℤ) := out.1 48
  have h187 : u 187 = ((nn*2+n+4+p : ℕ):ℤ) := out.1 187
  refine ⟨u,run,fr,?_,
    out.1 6,out.1 49,h187.trans (by dsimp only [nn]; omega),(out.1 189),(out.1 40).trans dim⟩
  apply Candidate.IntegerPreimage.KernelRegs.mk (n := n) (b := cp+1) (m := u) (out.1 4) (out.1 5) (out.1 7) (out.1 43) (out.1 44) (out.1 45)
  · exact h46.trans (by unfold Candidate.IntegerPreimage.normalAddr; dsimp only [b,nn]; omega)
  · exact h47.trans (by unfold Candidate.IntegerPreimage.adjAddr; dsimp only [b,nn]; omega)
  · exact h48.trans (by unfold Candidate.IntegerPreimage.productAddr; dsimp only [b,nn]; omega)
  · exact out.1 50

theorem layout_path {x : Ctx} {m : Memory} {i k : ℕ} (regs : Reloaded x i k m) (base : m 0 = x.w.ptr) :
    ∃ u, Steps x.w (block layoutOps) m u 18 ∧ SameOutside layoutCells m u ∧ Registers x.a.n (area x) u ∧
      u 6 = 2 ∧ u 49 = 1 ∧ u 187 = matrixPtr x ∧ u 189 = x.a.n ∧ u 40 = x.a.n := by
  have order := (x.slot_mono (show 0 ≤ x.k.val+1 by omega)).trans x.child_ptr.ge
  rw [x.slot_zero] at order
  have matrix := matrix_room x
  exact layout x.w.ptr x.child.ptr x.a.n base regs.child regs.dim regs.zero regs.one regs.two x.w.above.le
    (show matrixPtr x ≤ _ by have := x.child_room; omega) (workspace_room x)

end LinftySVP.Layered.Main.Impl.Build.RightCore
