import LinftySVP.Layered.Impl.ReduceBasis.MVFilterModel
import LinftySVP.Layered.Impl.ReduceBasis.MVSortResult
import LinftySVP.Layered.Impl.ReduceBasis.MVPacked
import LinftySVP.Layered.Impl.ReduceBasis.MVMatrixCopy

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
open Algorithm Structured Kit C5 ArrayKernel

def deltaAt (a d n : ℕ) := a+n*d
def keysAt (a d n : ℕ) := deltaAt a d n+d
def auxAt (a d n : ℕ) := keysAt a d n+3*n
def afterKeys (a d n : ℕ) := auxAt a d n+3*n
def endAt (a d n : ℕ) := afterKeys a d n+n*d
theorem end_value (a d n : ℕ) : endAt a d (2*n)=a+footprint d n := by dsimp [endAt,afterKeys,auxAt,keysAt,deltaAt,footprint]; ring

def bufferRegs : Finset ℕ := {48,49,202,203,204,205,206,207,208,209,210}
def mutable := locals 160 ∪ Finset.Ico 196 230
def writeArea (a d n : ℕ) := mutable ∪ Finset.Ico a (endAt a d n)
structure Registers (v : Memory) (a d n : ℕ) : Prop where
  base : v signed.val=(a : ℤ)
  diff : v Filter.diff.val=(deltaAt a d n : ℤ)
  count : v Sort.n.val=(n : ℤ)
  endPtr : v past.val=(endAt a d n : ℤ)

theorem buffers_path {a d n : ℕ} (v : Memory) (arenaPtr : v arena.val=(a : ℤ)) (dim : v rank.val=(d : ℤ))
    (ct : v count.val=(n : ℤ)) (lit : Literals v) :
    ∃ u, Physical buffers v u ∧ SameOutside bufferRegs v u ∧ Registers u a d (2*n) ∧
      u Sort.src.val=(keysAt a d (2*n) : ℤ) ∧ u Sort.dst.val=(auxAt a d (2*n) : ℤ) ∧
      u accepted.val=(endAt a d (2*n) : ℤ) ∧ u number.val=0 ∧ u bitsMax.val=1 := by
  let os : Ops := [mov signed arena,.add Sort.n count count,.mul addr Sort.n rank,.add diff signed addr,
    .add Sort.src diff rank,.add aux Sort.n Sort.n,.add aux aux Sort.n,.add Sort.dst Sort.src aux,
    .add past Sort.dst aux,.add past past addr,mov accepted past,.const number 0,.const bitsMax 1]
  obtain ⟨init, frame⟩ := Physical.blockFrame os v bufferRegs
  simp [arena,rank,count] at arenaPtr dim ct
  refine ⟨_,init,frame,⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    simp [os,bufferRegs,signed,diff,past,accepted,number,bitsMax,Sort.n,Sort.src,Sort.dst,rank,count,arena,
      zero,addr,aux,mov,endAt,afterKeys,auxAt,keysAt,deltaAt,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,arenaPtr,dim,ct,lit.1] <;> ring <;> simp

structure Source {m d} (B : Mat m d) (L : List (Coeff d)) (p s vp a : ℕ) (v : Memory) : Prop where
  basis : BasisAt B p s v
  before : ∀ (i : Fin m) (j : Fin d),p+i.val*s+2*j.val+1<a
  vecs : Packed v vp L
  high : 257<vp
  room : vp+L.length*d≤a
  vpReg : v facets.val=(vp : ℤ)
  length : v count.val=(L.length : ℤ)
  width : v wb.val=(C5.width B : ℤ)
  lit : Literals v

/-- The fixed in-place filter contract required by rank traversal. The output
points inside the very same work area used for signed keys and accepted vectors. -/
def BodyCorrect := ∀ {m d p s vp a : ℕ} (B : Mat m d) (L : List (Coeff d)) (v : Memory), Source B L p s vp a v →
    v arena.val=(a : ℤ) → ∀ ops pk : ℕ, Ledger v ops pk →
    let ans := C5.filterFacets B L
    ∃ (u : Memory) (start : ℕ), Physical body v u ∧ SameOutside (writeArea a d (2*L.length)) v u ∧
      a≤ start ∧ start+ans.out.length*d≤endAt a d (2*L.length) ∧ u Enum.output.val=(start : ℤ) ∧
      u Enum.length.val=(ans.out.length : ℤ) ∧ Packed u start ans.out ∧ Ledger u (ops+ans.localOps) (max pk ans.peak)

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Filter
