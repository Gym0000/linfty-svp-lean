import LinftySVP.Layered.Impl.ReduceBasis.SlideCount
import LinftySVP.Layered.Impl.ReduceBasis.LLLWidth

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideHead
open Algorithm Structured Kit ArrayKernel C5 SlideSteps

def inner : Counter := ⟨1,18,19,by decide,by decide,by decide⟩
def outer : Counter := ⟨1,20,21,by decide,by decide,by decide⟩
def arithmeticCells : Finset ℕ := {140,142,143,144,ctl}
def rowCells := arithmeticCells ∪ SlideCount.scratch inner

/-- U is a column-major canonical integer change. The compact oracle vector
can be null when it denotes zero. The output is a disjoint compact d-vector. -/
structure Raw {d k} (U : Change d) (z : Coeff k) (p zp dst : ℕ) (u : Memory) : Prop where
  rank : u 161=(d : ℤ)
  count : u 163=(k : ℤ)
  matrix : u 164=(p : ℤ)
  vector : u 165=(zp : ℤ)
  result : u 166=(dst : ℤ)
  high : 257<p
  pointer : zp=0 ∨ 257<zp
  destHigh : 257<dst
  matrixWord : ∀ i j, u (p+2*(j.val*d+i.val))=U i j
  answer : ∀ i : Fin k, (if zp=0 then 0 else u (zp+i.val))=z i
  matrixApart : ∀ i j : Fin d, p+2*(j.val*d+i.val)∉Finset.Ico dst (dst+d)
  vecApart : ∀ i : Fin k, zp≠0 → zp+i.val∉Finset.Ico dst (dst+d)

def area (dst d : ℕ) := rowCells ∪ SlideCount.scratch outer ∪ Finset.Ico dst (dst+d) ∪ {145}

theorem Raw.keep {d k U z p zp dst u v} (h : @Raw d k U z p zp dst u)
    (fr : SameOutside (area dst d) u v) : Raw U z p zp dst v := by
  have reg (n : ℕ) (hi : n≤166) (lo : 160≤n) : n∉area dst d := by
    have := h.destHigh
    simp [area,rowCells,arithmeticCells,SlideCount.scratch,inner,outer,Port.reg,show ctl=256 from rfl]; omega
  have heap (n : ℕ) (hi : 257<n) (sep : n∉Finset.Ico dst (dst+d)) : n∉area dst d := by
    simp [area,rowCells,arithmeticCells,SlideCount.scratch,inner,outer,Port.reg,show ctl=256 from rfl,sep]; omega
  refine ⟨(fr _ (reg _ (by decide) (by decide))).trans h.rank,(fr _ (reg _ (by decide) (by decide))).trans h.count,
    (fr _ (reg _ (by decide) (by decide))).trans h.matrix,(fr _ (reg _ (by decide) (by decide))).trans h.vector,
    (fr _ (reg _ (by decide) (by decide))).trans h.result,h.high,h.pointer,h.destHigh,?_,?_,h.matrixApart,h.vecApart⟩
  · intro i j
    exact (fr _ (heap _ (by have := h.high; omega) (h.matrixApart i j))).trans (h.matrixWord i j)
  · intro i
    by_cases null : zp=0
    · simpa [null] using h.answer i
    · have high : 257<zp := h.pointer.resolve_left null
      simpa [null] using (fr _ (heap _ (by omega) (h.vecApart i null))).trans (by simpa [null] using h.answer i)

def productOps : Ops := [.mul 143 178 161,.add 143 143 180,.add 143 143 143,.add 143 164 143,
    .load 143 143,.add 144 165 178,.load 144 144,.mul 143 143 144,.add 142 142 143]
def product : Text := .ifPos 165 (block productOps) .skip
def term : Text := .seq (block [.sub 140 163 178]) (.ifPos 140 product .skip)

def atTerm {d k} (U : Change d) (z : Coeff k) (p zp dst : ℕ) (i j : Fin d) (a : ℤ) (u : Memory) :=
  Raw U z p zp dst u ∧ u 180=(i.val : ℤ) ∧ u 178=(j.val : ℤ) ∧ u 142=a

private theorem skipAcc {P : Memory → Prop} (a : ℤ) (h : ∀ m, P m → m 142=a) :
    SlideSteps.Fragment .skip arithmeticCells P (fun m => m 142=a) :=
  ⟨⟨0,0,0⟩,fun _ _ m hm => ⟨m,_,Steps.skip _ _,le_rfl,SameOutside.refl _ _,h m hm⟩⟩

private theorem mulPath {d k} (U : Change d) (z : Coeff k) (p zp dst : ℕ) (i j : Fin d) (a : ℤ)
    (valid : j.val<k) (ptr : 257<zp) :
    SlideSteps.Fragment (block productOps) arithmeticCells (atTerm U z p zp dst i j a)
      (fun v => v 142=a+U i j*z ⟨j.val,valid⟩) := by
  let addr := p+2*(j.val*d+i.val)
  have ap : ((p : ℤ)+((j.val*d+i.val : ℕ) : ℤ)+((j.val*d+i.val : ℕ) : ℤ)).toNat=addr := by dsimp [addr]; omega
  have ac : ((p : ℤ)+(((j.val : ℤ)*d+i.val)+((j.val : ℤ)*d+i.val))).toNat=addr := by
    push_cast at ap; convert ap using 2 <;> ring
  have bv : ((zp : ℤ)+j.val).toNat=zp+j.val := by omega
  have data (m : Memory) (h : atTerm U z p zp dst i j a m) : m addr=U i j ∧ m (zp+j.val)=z ⟨j.val,valid⟩ :=
    ⟨h.1.matrixWord i j,by simpa [show zp≠0 by omega] using h.1.answer ⟨j.val,valid⟩⟩
  apply Fragment.uniformBlock (det := by simp [productOps,Named.Op.lower])
  · intro m v h g
    have l := data m h; have r := data v g
    have high : 257<addr := by dsimp [addr]; have := h.1.high; omega
    have na : addr≠143 := by omega
    have nz : zp+j.val≠143 := by omega
    have nz' : zp+j.val≠144 := by omega
    simp [productOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.eval,Op.instruction,memoryAddresses,
      operands,Finsupp.update_apply,h.1.rank,g.1.rank,h.1.matrix,g.1.matrix,h.1.vector,g.1.vector,
      h.2.1,g.2.1,h.2.2.1,g.2.2.1,h.2.2.2,g.2.2.2,ac,bv,na,nz,nz',l.1,l.2,r.1,r.2]
  · intro m h
    obtain ⟨x,y⟩ := data m h
    have high : 257<addr := by dsimp [addr]; have := h.1.high; omega
    have na : addr≠143 := by omega
    have nz : zp+j.val≠143 := by omega
    have nz' : zp+j.val≠144 := by omega
    refine ⟨evalBlock_frame (by simp [productOps,writesIn,arithmeticCells,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [productOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1.rank,h.1.matrix,h.1.vector,
      h.2.1,h.2.2.1,h.2.2.2,ac,bv,na,nz,nz',x,y]

theorem termPath {d k} (U : Change d) (z : Coeff k) (p zp dst : ℕ) (i j : Fin d) (a : ℤ) :
    SlideSteps.Fragment term arithmeticCells (atTerm U z p zp dst i j a)
      (fun v => v 142=a+U i j*first z j) := by
  let P := atTerm U z p zp dst i j a
  let Q (u : Memory) := P u ∧ u 140=(k : ℤ)-j.val
  have init : SlideSteps.Fragment (block [.sub 140 163 178]) arithmeticCells P Q := by
    apply Fragment.uniformBlock (det := by simp [Named.Op.lower])
    · intro m v h g
      simp [blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,h.1.count,g.1.count,h.2.2.1,g.2.2.1]
    · intro m h
      let E : Finset ℕ := {140}
      have fr : SameOutside E m (evalBlock [.sub 140 163 178] m) := by
        apply evalBlock_frame; simp [E,writesIn,Named.Op.lower,bank,Op.writeAddress]
      have small : E⊆arithmeticCells := by decide
      have lr := h.1.keep (fr.mono (small.trans (((Finset.subset_union_left.trans Finset.subset_union_left).trans
        Finset.subset_union_left).trans Finset.subset_union_left)))
      exact ⟨fr.mono small,⟨lr,(fr 180 (by decide)).trans h.2.1,(fr 178 (by decide)).trans h.2.2.1,
        (fr 142 (by decide)).trans h.2.2.2⟩,by simp [evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1.count,h.2.2.1]⟩
  have reset (x : ℤ) (m : Memory) (h : m 142=x) : m.update ctl 1 142=x := by
    simpa [Finsupp.update_apply,show ctl=256 from rfl] using h
  apply init.seq
  by_cases valid : j.val<k
  · apply Fragment.yes (x := (k : ℤ)-j.val) (by omega) (fun _ h => h.2)
    by_cases null : zp=0
    · subst zp
      apply Fragment.no (x := 0) (by decide) (fun _ h => h.1.1.vector) (by simp [arithmeticCells]) (reset _)
      apply skipAcc
      intro m h
      have zero := h.1.1.answer ⟨j.val,valid⟩
      simp at zero
      simp [first,valid,←zero,h.1.2.2.2]
    · apply Fragment.yes (x := (zp : ℤ)) (by omega) (fun _ h => h.1.1.vector)
      by_cases high : 257<zp
      · apply (mulPath U z p zp dst i j a valid high).weaken (fun _ h => h.1)
        intro u h; simpa [first,valid] using h
      · refine ⟨⟨0,0,0⟩,fun _ _ _ h => False.elim ?_⟩
        exact high (h.1.1.pointer.resolve_left null)
  · apply Fragment.no (x := (k : ℤ)-j.val) (by omega) (fun _ h => h.2) (by simp [arithmeticCells]) (reset _)
    apply skipAcc
    intro m h; simp [first,valid,h.1.2.2.2]

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideHead
