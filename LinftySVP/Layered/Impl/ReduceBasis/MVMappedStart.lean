import LinftySVP.Layered.Impl.ReduceBasis.MVMappedCode

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open SlideInstall (Data)
open SlideWire (word changeGrid)

structure Room (c up fp m d : ℕ) : Prop where
  cHigh : 257<c
  uHigh : 257<up
  basisEnd : c+2*(m*d)≤fp
  changeEnd : up+2*(d*d)≤fp

structure Input {m d} (B : Mat m d) (s : Run (Change d)) (c up fp desc count : ℕ) (u : Memory) : Prop where
  rows : u 160=(m : ℤ)
  dim : u 161=(d : ℤ)
  stride : u 162=((2*d : ℕ) : ℤ)
  source : u 164=(c : ℤ)
  framePtr : u 168=(fp : ℤ)
  changePtr : u 194=(up : ℤ)
  widthB : u 215=(width B : ℤ)
  cash : Ledger u s.localOps s.peak
  work : u 218=(s.work : ℤ)
  descPtr : u 249=(desc : ℤ)
  length : u 250=(count : ℤ)
  transformed : Data (word (applyChange B s.out)) c u
  change : Data (word (changeGrid s.out)) up u

def nested {α} (s : Run α) := (s.calls.map Query.ops).sum
def keptRegs : Finset ℕ := {249,250,251,253,254,255}
def keptCells (fp up d : ℕ) := keptRegs ∪ {fp,fp+1} ∪ Finset.Ico up (up+2*(d*d))

structure Saved {m d} (B : Mat m d) (s : Run (Change d)) (fp up desc count : ℕ) (u : Memory) : Prop where
  origin : u 255=(fp : ℤ)
  widthB : u fp=(width B : ℤ)
  changePtr : u (fp+1)=(up : ℤ)
  oldOps : u 253=(s.localOps : ℤ)
  oldPeak : u 254=(s.peak : ℤ)
  children : u 251=(nested s : ℤ)
  descPtr : u 249=(desc : ℤ)
  length : u 250=(count : ℤ)
  change : Data (word (changeGrid s.out)) up u

theorem Saved.keep {m d B s fp up desc n v u E} (a : @Saved m d B s fp up desc n u)
    (fr : SameOutside E u v) (free : ∀ i∈keptCells fp up d, i∉E) : Saved B s fp up desc n v := by
  have eq (i) (h : i∈keptCells fp up d) := fr i (free i h)
  have reg (i) (h : i∈keptRegs) := eq i (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  refine ⟨(reg _ (by decide)).trans a.origin,(eq _ (by simp [keptCells])).trans a.widthB,
    (eq _ (by simp [keptCells])).trans a.changePtr,(reg _ (by decide)).trans a.oldOps,
    (reg _ (by decide)).trans a.oldPeak,(reg _ (by decide)).trans a.children,
    (reg _ (by decide)).trans a.descPtr,(reg _ (by decide)).trans a.length,?_⟩
  intro i
  have k := i.isLt
  exact (eq _ (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨Nat.le_add_right ..,Nat.add_lt_add_left k _⟩))).trans (a.change i)

def startWrites (fp : ℕ) := Finset.Ico 10 257 ∪ {fp,fp+1}
theorem save_path {m d} (B : Mat m d) (s : Run (Change d)) {c up fp desc n u}
    (room : Room c up fp m d) (h : Input B s c up fp desc n u) :
    let v := evalBlock saveOps u
    Physical (block saveOps) u v ∧ SameOutside (startWrites fp) u v ∧ Saved B s fp up desc n v ∧
      BasisCopy.Input (applyChange B s.out) c (preparedBase fp d) v := by
  intro v
  obtain ⟨hc,hu,ce,ue⟩ := room
  have paid : u 216=(s.localOps : ℤ) := h.cash.1
  have peak : u 217=(s.peak : ℤ) := h.cash.2
  have base : ((fp : ℤ)+1).toNat=fp+1 := by omega
  have nf (i : ℕ) (hi : i≤255) : (i=fp) = False := eq_false (by omega)
  have nf' (i : ℕ) (hi : i≤255) : (fp=i) = False := eq_false (by omega)
  have nn (i : ℕ) (hi : i≤255) : (i=fp+1) = False := eq_false (by omega)
  have nn' (i : ℕ) (hi : i≤255) : (fp+1=i) = False := eq_false (by omega)
  let W : Finset ℕ := {150,151,168,251,253,254,255,fp,fp+1}
  have run := Physical.blockRun saveOps u (by simp [saveOps,Named.Op.lower])
  have fr : SameOutside W u v := evalBlock_frame (by
    simp (disch := decide) [saveOps,W,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,h.framePtr,base,nf,nf',nn,nn'])
  have sub : W⊆startWrites fp := by intro i hi; simp [startWrites,W] at *; omega
  have src : Data (word (applyChange B s.out)) c v := fun i =>
    (fr _ (by have := i.isLt; change i.val<2*(m*d) at this; simp [W]; omega)).trans (h.transformed i)
  have uu : Data (word (changeGrid s.out)) up v := fun i =>
    (fr _ (by have := i.isLt; change i.val<2*(d*d) at this; simp [W]; omega)).trans (h.change i)
  have bill : (s.work : ℤ)-(s.localOps : ℤ)=(nested s : ℤ) := by simp [Run.work,nested]
  refine ⟨run,fr.mono sub,⟨?_,?_,?_,?_,?_,?_,(fr _ (by simp [W]; omega)).trans h.descPtr,
    (fr _ (by simp [W]; omega)).trans h.length,uu⟩,
    (fr _ (by simp [W]; omega)).trans h.rows,(fr _ (by simp [W]; omega)).trans h.dim,
    (fr _ (by simp [W]; omega)).trans h.stride,(fr _ (by simp [W]; omega)).trans h.source,?_,src⟩
  all_goals simp (disch := decide) [v,saveOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,
    h.framePtr,h.changePtr,h.widthB,paid,peak,h.work,h.dim,base,bill,preparedBase,answerBase,nf,nf',nn,nn'] <;> ring

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
