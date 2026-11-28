import LinftySVP.Layered.Impl.ReduceBasis.SlideTransferPaid
import LinftySVP.Layered.Impl.ReduceBasis.SlideDescriptors
import LinftySVP.Layered.Impl.ReduceBasis.SlideFrameCopyPaid

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTransfer
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
local notation "Bank" => SlideDescriptors.bank

def Payload {m d} (A : Mat m d) (compact : Bool) (src : ℕ) (u : Memory) : Prop :=
  (∀ i j, u (src+pitch compact*linear i j)=(A i j).num) ∧
  (∀ i j, (if compact then 1 else u (src+pitch compact*linear i j+1))=((A i j).den : ℤ))

def FrameInput {m d} (A : Mat m d) (compact : Bool) (fp ms ds ss ts src dst : ℕ) (u : Memory) : Prop :=
  SlideDescriptors.Source fp ms ds ss m d src u ∧ u (fp+ts)=(dst : ℤ) ∧ Payload A compact src u

theorem compactData {d} (U : Change d) (src : ℕ) (u : Memory) (h : Columns.Stored u src U) :
    Payload (FasterSVP.GDD26.intMatrixRat U) true src u := by
  constructor
  · intro i j
    simpa [pitch,linear,Columns.addr,Nat.add_assoc,FasterSVP.GDD26.intMatrixRat] using h i j
  · intro i j; simp [FasterSVP.GDD26.intMatrixRat]

theorem pairData {m d} (A : Mat m d) (src : ℕ) (u : Memory) (h : SlideArray.Basis u src A) :
    Payload A false src u := ⟨fun i j => (h i j).num,fun i j => (h i j).den⟩

private theorem keepData {m d} {A : Mat m d} {compact src u v} (hi : 257<src)
    (fr : SameOutside Bank u v) (h : Payload A compact src u) : Payload A compact src v := by
  refine ⟨fun i j => (fr _ (by simp [SlideDescriptors.bank]; omega)).trans (h.1 i j),?_⟩
  intro i j
  cases compact
  · exact (fr _ (by simp [SlideDescriptors.bank]; omega)).trans (h.2 i j)
  · exact h.2 i j

def setup (ms ds ss ts : ℕ) := [SlideWorkspace.basic ms ds ss,SlideWorkspace.get ts 166]
def frameFee (compact : Bool) (m d : ℕ) := 12+tableFee compact m d

/-- The real frame caller loads all four registers before the nested physical transpose. -/
theorem frame {m d} (A : Mat m d) (compact : Bool) (fp ms ds ss ts src dst : ℕ)
    (hf : 257<fp) (hs : 257<src) (hd : 257<dst)
    (sep : src+pitch compact*(m*d)≤dst ∨ dst+2*(m*d)≤ src) :
    Paid (SlideMatrices.transfer compact ms ds ss ts) (SlideFrameCopy.external dst (2*(m*d)))
      (FrameInput A compact fp ms ds ss ts src dst)
      (fun v => ∀ i j, Rational.Pair v (dst+2*linear j i) (A i j)) (frameFee compact m d) := by
  let E := SlideFrameCopy.external dst (2*(m*d))
  let P := FrameInput A compact fp ms ds ss ts src dst
  let Q (u : Memory) := SlideDescriptors.Basic src m d u ∧ u 3=(fp : ℤ) ∧ u (fp+ts)=(dst : ℤ) ∧ Payload A compact src u
  have inc : Bank ⊆ E := Finset.subset_union_left
  have prep : SlideSteps.Fragment (seqs (setup ms ds ss ts)) E P (Input A compact src dst) := by
    have rd := (SlideDescriptors.basic fp ms ds ss m d src hf).weaken (P' := P) (fun _ h => h.1) (fun _ => id)
    have read : SlideSteps.Fragment (SlideWorkspace.basic ms ds ss) E P Q :=
      SlideCount.retain rd inc (fun _ _ h fr all => ⟨all,(fr 3 (by decide)).trans h.1.1,
        (fr _ (by simp [SlideDescriptors.bank]; omega)).trans h.2.1,keepData hs fr h.2.2⟩)
    have dest := (SlideWorkspace.getPath (i := ts) (z := (dst : ℤ)) 166 hf).weaken
      (P' := Q) (fun _ h => ⟨h.2.1,h.2.2.1⟩) (fun _ => id)
    have sub : ({155,166} : Finset ℕ)⊆ Bank := by decide
    apply read.seq
    apply Fragment.seq (g := SlideSwitch.skip _ _)
    apply SlideCount.retain dest (sub.trans inc)
    intro u v h fr out
    have data := keepData hs (fr.mono sub) h.2.2.2
    exact ⟨(fr 160 (by decide)).trans h.1.1,(fr 161 (by decide)).trans h.1.2.1,
      (fr 164 (by decide)).trans h.1.2.2,out,hs,hd,sep,data.1,data.2⟩
  have paidSetup := SlideStraightCost.paid prep (show SlideStraightCost.price (seqs (setup ms ds ss ts))=some 12 from rfl)
  obtain ⟨b,go⟩ := paid A compact src dst hd
  apply SlideLink.paid (setup ms ds ss ts) _ paidSetup
  refine ⟨b,fun w fit u hu => ?_⟩
  obtain ⟨v,k,st,bd,fr,out⟩ := go w fit u hu
  have sub : SlidePlane.region dst m d⊆E := by
    intro i hi
    simp [E,SlidePlane.region,SlidePlane.table,SlidePlane.locals,SlideCount.scratch,
      SlideMatrices.row,SlideMatrices.col,Port.reg,SlideFrameCopy.external,show ctl=256 from rfl] at *
    omega
  exact ⟨v,k+0,st.seq (Steps.skip w v),by omega,fr.mono sub,out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideTransfer
