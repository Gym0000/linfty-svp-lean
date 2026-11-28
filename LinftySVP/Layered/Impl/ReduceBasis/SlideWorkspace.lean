import LinftySVP.Layered.Impl.ReduceBasis.SlideCount
import LinftySVP.Layered.Impl.ReduceBasis.LLLEntry

/-! Direct register 3 holds a pointer to the parent's heap frame. These
operations address compile-time frame fields and leave the frame pointer live. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideWorkspace
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

def getOps (i : ℕ) (r : R) : Ops := [.const 155 (i : ℤ),.add 155 3 155,.load r 155]
def putOps (i : ℕ) (r : R) : Ops := [.const 155 (i : ℤ),.add 155 3 155,.store 155 r]
def get (i : ℕ) (r : R) : Text := block (getOps i r)
def put (i : ℕ) (r : R) : Text := block (putOps i r)

theorem getPath {fp i : ℕ} {z : ℤ} (r : R) (above : 257<fp) :
    SlideSteps.Fragment (get i r) {155,r.val} (fun u => u 3=(fp : ℤ) ∧ u (fp+i)=z) (fun v => v r.val=z) := by
  have loc : ((fp : ℤ)+i).toNat=fp+i := by omega
  have ne : fp+i≠155 := by omega
  apply Fragment.uniformBlock (det := by simp [getOps,Named.Op.lower])
  · intro a b h g
    simp [getOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,h.1,g.1,h.2,g.2,loc,ne]
  · intro a h
    exact ⟨evalBlock_frame (by simp [getOps,writesIn,Named.Op.lower,bank,Op.writeAddress]),
      by simp [getOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2,loc,ne]⟩

theorem putPath {fp i : ℕ} {z : ℤ} (r : R) (notTmp : r.val≠155) :
    SlideSteps.Fragment (put i r) {155,fp+i} (fun u => u 3=(fp : ℤ) ∧ u r.val=z) (fun v => v (fp+i)=z) := by
  have loc : ((fp : ℤ)+i).toNat=fp+i := by omega
  apply Fragment.uniformBlock (det := by simp [putOps,Named.Op.lower])
  · intro a b h g
    simp [putOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,h.1,g.1,h.2,g.2,loc,notTmp]
  · intro a h
    exact ⟨evalBlock_frame (by simp [putOps,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,h.1,loc]),
      by simp [putOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2,notTmp,loc]⟩

def set (i : ℕ) (z : ℤ) : Text := .seq (op (.const 152 z)) (put i 152)
def move (dst src : ℕ) : Text := .seq (get src 152) (put dst 152)
def addSlot (dst a b : ℕ) : Text := seqs [get a 152,get b 153,op (.add 152 152 153),put dst 152]
def mulSlot (dst a b : ℕ) : Text := seqs [get a 152,get b 153,op (.mul 152 152 153),put dst 152]
def offset (dst a : ℕ) (n : ℕ) : Text :=
  seqs [get a 152,block [.const 153 (n : ℤ),.add 152 152 153],put dst 152]
def subNat (dst a b : ℕ) : Text :=
  seqs [get a 152,get b 153,op (.sub 152 152 153),.ifPos 152 .skip (op (.const 152 0)),put dst 152]

def basic (m d p : ℕ) : Text := seqs [get m 160,get d 161,get p 164]
def stride : Text := op (.add 162 161 161)
def layout (m d p : ℕ) : Text := .seq (basic m d p) LLL.prepare
def twoWords (dst m d : ℕ) : Text :=
  seqs [get m 152,get d 153,block [.mul 152 152 153,.add 152 152 152],put dst 152]
def basisWidth (m d p result : ℕ) : Text :=
  seqs [MV.constants,basic m d p,stride,MV.basisWidth,put result MV.wb]
def coeffWidth (d p result : ℕ) : Text :=
  seqs [MV.constants,get d 161,get p 170,MV.coeffWidth 170 139,put result 139]
def charge (arg ops peak : ℕ) : Text :=
  seqs [MV.constants,get arg MV.widthArg,get ops MV.ledger,get peak MV.peak,MV.charge,
    put ops MV.ledger,put peak MV.peak]
def collect (ops peak : ℕ) : Text :=
  seqs [get ops 152,op (.add 152 152 MV.ledger),put ops 152,get peak 152,
    op (.sub 153 MV.peak 152),.ifPos 153 (put peak MV.peak) .skip]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideWorkspace
