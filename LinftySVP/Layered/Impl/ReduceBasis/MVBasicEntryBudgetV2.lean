import LinftySVP.Layered.Impl.ReduceBasis.MVBasicCoreFundingV2
import LinftySVP.Layered.Impl.ReduceBasis.TopChildSeed

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open ArrayAudit (facts)
set_option maxRecDepth 12000
open private basic_init from LinftySVP.Layered.Impl.ReduceBasis.MVBasicReturn
open private Mapped.ready from LinftySVP.Layered.Impl.ReduceBasis.MVMappedSelect

private theorem initialFields {m d} (B : Mat m d) (p : ℕ) (hp : 257<p) :
    let q := BasicPreparation.scratch p m d
    Fragment (block basicOps) Face.bankArea (BasicPreparation.Output q B)
      (Input B (lll B) q (LLL.uBase q m d) (frame p m d) 0 0) := by
  intro q
  apply Fragment.uniformBlock (det := by simp [basicOps,Named.Op.lower])
  · intro a b u v
    have ua : a 216=((lll B).localOps : ℤ) := u.cash.1
    have vb : b 216=((lll B).localOps : ℤ) := v.cash.1
    simp [basicOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,u.dim,v.dim,u.cache,v.cache,ua,vb]
  · exact fun _ h => (basic_init p hp B h).2

private theorem savedFields {m d} (B : Mat m d) (s : Run (Change d)) {c up fp desc n}
    (room : Room c up fp m d) :
    Fragment (block saveOps) (startWrites fp) (Input B s c up fp desc n)
      (fun v => Saved B s fp up desc n v ∧ BasisCopy.Input (applyChange B s.out) c (preparedBase fp d) v) := by
  apply Fragment.uniformBlock (det := by simp [saveOps,Named.Op.lower])
  · intro a b u v
    have high : 257<fp := by have := room.cHigh; have := room.basisEnd; omega
    have base : ((fp : ℤ)+1).toNat=fp+1 := by omega
    have away (r : ℕ) (h : r≤255) : (r=fp) = False := eq_false (by omega)
    have away' (r : ℕ) (h : r≤255) : (fp=r) = False := eq_false (by omega)
    have next (r : ℕ) (h : r≤255) : (r=fp+1) = False := eq_false (by omega)
    have next' (r : ℕ) (h : r≤255) : (fp+1=r) = False := eq_false (by omega)
    have ua : a 216=(s.localOps : ℤ) := u.cash.1
    have va : b 216=(s.localOps : ℤ) := v.cash.1
    have ub : a 217=(s.peak : ℤ) := u.cash.2
    have vb : b 217=(s.peak : ℤ) := v.cash.2
    simp (disch := decide) [saveOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,u.framePtr,v.framePtr,u.changePtr,v.changePtr,u.widthB,v.widthB,
      u.dim,v.dim,u.work,v.work,ua,va,ub,vb,base,away,away',next,next']
  · exact fun _ h => (save_path B s room h).2

private theorem rankFields {m d} (C : Mat m d) (t : ℕ) (ht : 257<t) :
    Fragment (block rankOps) rankWrites (BasisCopy.Output C t) (Represents (facts (Rank.seed t C))) := by
  apply Fragment.uniformBlock (det := by simp [rankOps,Named.Op.lower])
  · intro a b u v
    simp [rankOps,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,u.rank,v.rank,u.rows,v.rows,u.src,v.src]
  · intro u h
    obtain ⟨_,fr,mat,ar⟩ := Mapped.ready C t ht u h
    refine ⟨fr,Top.rankSeed C t _ ?_ ?_ ?_⟩
    · intro i
      fin_cases i <;> first | exact mat.height | exact mat.columns | simpa [stride,Nat.cast_mul] using mat.pitch
    · intro i
      fin_cases i <;> first | exact mat.first | simpa [Rank.savedAt] using ar |
        simp [rankOps,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
    · intro i j
      simpa only [show t+i.val*(2*d)+2*j.val=t+2*(i.val*d+j.val) by ring] using mat.cell i j

def basicFront : Text := .seq BasicPreparation.code (.seq (block basicOps)
  (.seq (block saveOps) (.seq BasisCopy.code (block rankOps))))

/-- A single budget for both copies, the full selected LLL, and every instruction
through the last store into the prepared seed. No initial word above the input
packet, or outside its seed registers, is constrained. -/
theorem basic_front_paid {m d} (B : Mat m d) (p : ℕ) (hp : 257<p) :
    let q := BasicPreparation.scratch p m d
    let fp := frame p m d
    let t := preparedBase fp d
    let C := applyChange B (lll B).out
    Paid basicFront (basicArea p m d).cells (Represents (facts (Rank.seed p B)))
      (fun v => Saved B (lll B) fp (LLL.uBase q m d) 0 0 v ∧ Represents (facts (Rank.seed t C)) v)
      (SlideLLL.arraySteps (p := q) (by dsimp [q,BasicPreparation.scratch]; omega) B+
        2*(12+10*BasisCopy.size m d)+basicOps.length+saveOps.length+rankOps.length) := by
  intro q fp t C
  have hq : 257<q := by dsimp [q,BasicPreparation.scratch]; omega
  have room := basicRoom p m d hp
  have he : q+2*(m*d)≤fp := room.basisEnd
  have upHigh : 257<LLL.uBase q m d := room.uHigh
  have hu : LLL.uBase q m d+2*(d*d)≤fp := room.changeEnd
  have ht : 257<t := by dsimp [t,preparedBase,answerBase]; omega
  have qt : q+BasisCopy.size m d≤t := by dsimp [BasisCopy.size,t,preparedBase,answerBase]; omega
  let E := (basicArea p m d).cells
  have lim : t+2*(m*d)≤Rank.limit t m d := planeEnd t m d
  have t0 : fp+2≤t := by dsimp [t,preparedBase,answerBase]; omega
  have f0 : Face.bankArea⊆E := Finset.subset_union_left
  have f1 : (BasisCopy.cells q (BasisCopy.size m d))⊆E :=
    Finset.union_subset_union (by rfl) (Finset.Ico_subset_Ico le_rfl (by change q+2*(m*d)≤Rank.limit t m d; omega))
  have f2 : LLL.owned q m d⊆E := Finset.union_subset_union (by decide)
    (Finset.Ico_subset_Ico le_rfl (by change fp≤Rank.limit t m d; omega))
  have f3 : startWrites fp⊆E := by
    intro i hi
    change i∈Face.bankArea ∪ Finset.Ico q (Rank.limit t m d)
    simp [startWrites,Face.bankArea] at hi ⊢
    omega
  have f4 : BasisCopy.exactArea t (BasisCopy.size m d)⊆E := Finset.union_subset_union (by decide)
    (Finset.Ico_subset_Ico (by change q≤t; omega) lim)
  have f5 : rankWrites⊆E := (by decide : rankWrites⊆Face.bankArea).trans f0
  obtain ⟨b₁,copy₁⟩ := BasisCopy.paid B p q hp hq (Or.inr le_rfl)
  obtain ⟨b₂,lllRun⟩ := BasicPreparation.raw q hq B
  obtain ⟨b₃,init⟩ := initialFields B p hp
  obtain ⟨b₄,save⟩ := savedFields (desc := 0) (n := 0) B (lll B) room
  obtain ⟨b₅,copy₂⟩ := BasisCopy.paid C q t hq ht (Or.inr qt)
  obtain ⟨b₆,headers⟩ := rankFields C t ht
  refine ⟨b₁.join (b₂.join (b₃.join (b₄.join (b₅.join b₆)))),?_⟩
  intro w fit u entry
  simp only [Budget.fits_join] at fit
  obtain ⟨a,i,ci,pi,fi,src⟩ := copy₁ w fit.1 u (BasicPreparation.seed p hp B entry)
  obtain ⟨b,j,lj,_,fj,out⟩ := lllRun w fit.2.1 a src
  obtain ⟨c,k,ik,_,fk,pre⟩ := init w fit.2.2.1 b out
  obtain ⟨e,l,sl,_,fl,keep,mat⟩ := save w fit.2.2.2.1 c pre
  obtain ⟨g,n,cn,pn,_,plane⟩ := copy₂ w fit.2.2.2.2.1 e mat
  obtain ⟨_,narrow,fg,_⟩ := BasisCopy.narrow C q t hq ht (Or.inr qt) mat
  rw [←narrow.memory cn] at fg
  obtain ⟨v,o,ro,_,fo,seed⟩ := headers w fit.2.2.2.2.2 g plane
  have pj := SlideOracleV2.copied_lll_count B hq src
  rw [Executed.of_steps lj] at pj
  have blocks {os : Ops} {x y : Memory} {j} (go : Steps w (block os) x y j)
      (det : ∀ op∈os, ∀ i, op.lower bank 0≠.fairBit i) : j=os.length :=
    (Executed.of_steps go).symm.trans (Executed.block os x det)
  have pk := blocks ik (by simp [basicOps,Named.Op.lower])
  have pl := blocks sl (by simp [saveOps,Named.Op.lower])
  have po := blocks ro (by simp [rankOps,Named.Op.lower])
  change Saved B (lll B) fp (LLL.uBase q m d) 0 0 e at keep
  have keepC := keep.keep fg (by
    intro x hx; simp [keptCells,keptRegs,BasisCopy.exactArea,BasisCopy.bankWrites,show ctl=256 from rfl] at hx ⊢; omega)
  refine ⟨v,_,(ci.seq lj).seq (ik.seq (sl.seq (cn.seq ro))),?_,
    (((((fi.mono f1).trans (fj.mono f2)).trans (fk.mono f0)).trans (fl.mono f3)).trans (fg.mono f4)).trans (fo.mono f5),
    keepC.keep fo ?_,seed⟩
  · change i+j+(k+(l+(n+o))) ≤ _
    omega
  · intro x hx
    simp [keptCells,keptRegs,rankWrites] at hx ⊢; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Mapped
