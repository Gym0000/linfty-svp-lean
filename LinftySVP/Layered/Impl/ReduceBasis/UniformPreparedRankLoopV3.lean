import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRankStartV3

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
set_option linter.unusedSimpArgs false

/-- The per-rank step count can depend on placement. As at the outer
endpoint, its intrinsic operand width depends only on data and rank. -/
structure RankStepBounds where
  steps : ∀ {m d : ℕ}, ℕ → Mat m d → Fin d → ℕ
  words : ∀ {m d : ℕ}, Mat m d → Fin d → ℕ

def RankStepBounds.maxSteps (F : RankStepBounds) {m d} (p : ℕ) (B : Mat m d) :=
  Finset.univ.sup (fun i : Fin d => F.steps p B i)
def RankStepBounds.maxWords (F : RankStepBounds) {m d} (B : Mat m d) :=
  Finset.univ.sup (fun i : Fin d => F.words B i)
def RankStepBounds.rankSteps (F : RankStepBounds) {m d} (p : ℕ) (B : Mat m d) :=
  (15+5*d)+(3+(3+F.maxSteps p B)*d+2)
def RankStepBounds.entry {m d : ℕ} {B : Mat m d} {p r : ℕ} (h : r≤d) (v : Memory) : Prop :=
  @Rank.Frame m d B p r h v ∧ v target.val=0 ∧ Ledger v (Rank.prefixResult B r h).localOps (Rank.prefixResult B r h).peak

/-- The caller starts each representative pass on the saved original
pitch with its prior prefix ledger. It needs the returned target for the
next Height.save. The matrix, list and ledger are independently recovered
from the same Rank.next via next_path. -/
def RankStepBounds.Valid (F : RankStepBounds) : Prop :=
  ∀ {m d} (p : ℕ) (B : Mat m d) (high : 257<p) (i : Fin d) (w : Window),
    (⟨F.steps p B i,Rank.limit p m d,F.words B i+addressBits (Rank.limit p m d)+2⟩ : Budget).fits w →
    ∀ v, @RankStepBounds.entry m d B p i.val i.isLt.le v →
      ∃ u k, Steps w Rank.next v u k ∧ k≤F.steps p B i ∧ u target.val=0

private theorem resetRankEntry {m d p r : ℕ} {B : Mat m d} {dim : r≤d} {v : Memory}
    (h : @RankStepBounds.entry m d B p r dim v) : @RankStepBounds.entry m d B p r dim (v.update ctl 1) :=
  let fr := SameOutside.update_singleton v ctl 1
  ⟨h.1.reset,(fr 165 (by decide)).trans h.2.1,h.2.2.keep fr (by decide) (by decide)⟩

theorem rankLoopOfSteps {m d p : ℕ} (F : RankStepBounds) (valid : F.Valid) (B : Mat m d) (hp : 257<p) (hd : 0<d)
    (w : Window) (fit : (⟨0,Rank.limit p m d,F.maxWords B+addressBits (Rank.limit p m d)+2⟩ : Budget).fits w)
    (r : ℕ) (dim : r≤d) (v : Memory) (h : @RankStepBounds.entry m d B p r dim v) :
    ∃ u k, Steps w (.whilePos Rank.remaining Rank.next) v u k ∧ k≤3+(3+F.maxSteps p B)*(d-r) ∧
      @RankStepBounds.entry m d B p d le_rfl u := by
  let T := Rank.limit p m d
  have wide : F.maxWords B+addressBits T+2≤(w.env 0).width := fit.2
  have aw : T.size≤(w.env 0).width := by change addressBits T≤_; omega
  obtain ⟨low,_,pitch,_,_⟩ := rankRoom (m:=m) hp hd
  have cap := low.trans fit.1
  obtain ⟨shape,zero,paid⟩ := h
  have sup (f : Fin d → ℕ) (i : Fin d) : f i ≤ Finset.univ.sup f :=
    Finset.le_sup (Finset.mem_univ i)
  have guard : bits (v Rank.remaining.val)≤(w.env 0).width := shape.left ▸ (Nat.size_le_size (by omega : d-r≤T)).trans aw
  by_cases more : r<d
  · let i : Fin d := ⟨r,more⟩
    have iw : F.words B i≤F.maxWords B := sup _ i
    obtain ⟨b,k,step,kf,targetB⟩ := valid p B hp i w
      ⟨fit.1,by change F.words B i+addressBits T+2≤_; omega⟩ v ⟨shape,zero,paid⟩
    obtain ⟨b',old,_,nextShape,fee⟩ := Rank.next_path Filter.body_correct shape more 0 0 (by simpa only [Nat.zero_add,Nat.zero_max] using paid)
    obtain rfl : b=b' := old.memory step
    simp only [Nat.zero_add,Nat.zero_max] at fee
    obtain ⟨u,j,tail,jf,last⟩ := rankLoopOfSteps F valid B hp hd w fit (r+1) more _
      (resetRankEntry ⟨nextShape,targetB,fee⟩)
    refine ⟨_,_,Steps.whileMore (by (rw [shape.left]; omega)) cap guard step tail,?_,last⟩
    have ik : F.steps p B i≤F.maxSteps p B := sup _ i
    rw [show d-r=(d-(r+1))+1 by omega,Nat.mul_succ]; omega
  · obtain rfl : r=d := by omega
    exact ⟨_,3,Steps.whileDone (by rw [shape.left]; simp) cap guard,by simp,resetRankEntry ⟨shape,zero,paid⟩⟩
termination_by d-r
decreasing_by omega

theorem rankBodyOfSteps (F : RankStepBounds) (valid : F.Valid) {m d p : ℕ} (B : Mat m d) (hp : 257<p) (hd : 0<d) :
    StageRuns Rank.body (fun v => UniformPreparedTail.RankEntry B p v ∧ v target.val=0)
      ((UniformPreparedResources.ofBounds (fun p C => F.rankSteps p C) (fun C => F.maxWords C)).budget p B) := by
  intro win fit v initial
  let T := Rank.limit p m d
  have top : T≤win.hi := fit.1
  have aw : T.size≤(F.maxWords B+addressBits T+2) := by change T.size≤F.maxWords B+T.size+2; omega
  obtain ⟨a,i,start,ij,_,frame,targetA,paid⟩ := rankStartIn B hd hp le_rfl aw win fit v initial
  obtain ⟨b,j,loop,jk,last⟩ := rankLoopOfSteps F valid B hp hd win fit 0 (Nat.zero_le _) a ⟨frame,targetA,paid⟩
  obtain ⟨low,_,_,save,slots⟩ := rankRoom (m:=m) hp hd
  have len := Rank.rank_size B
  have src : b 166=(Rank.savedAt p m d:ℤ) := last.1.facets
  have cnt : b 167=((C5.rankFacets d B).out.length:ℤ) := last.1.count
  let os : Ops := [mov Enum.output facets,mov Enum.length count]
  have rd (n : ℕ) (hn : n≤T) : addressBits n≤(win.env 0).width := (Nat.size_le_size hn).trans (aw.trans (fit.2))
  have zW : bits (0:ℤ)≤(win.env 0).width := Nat.zero_le _
  have tail : safeBlock win os b := by
    simp [os,mov,zero,Enum.output,Enum.length,facets,count,safeBlock,safeOp,Named.Op.lower,bank,Op.eval,Op.instruction,
      memoryAddresses,operands,Finsupp.update_apply,src,cnt,last.1.lit.1,rd _ save,rd _ (len.trans slots),zW] <;> omega
  have all := appendSteps (xs:=Rank.startParts) (ys:=[.whilePos Rank.remaining Rank.next,block os]) start
    (loop.seq ((Steps.block os tail).seq (Steps.skip _ _)))
  refine ⟨_,_,all,?_⟩
  change i≤15+5*d at ij
  simp only [Nat.sub_zero] at jk
  change i+(j+(2+0))≤(15+5*d)+(3+(3+F.maxSteps p B)*d+2)
  omega

theorem endpointOfRankSteps (F : RankStepBounds) (valid : F.Valid) :
    UniformPreparedSpec.Endpoint (resources (fun t C => 5+(F.rankSteps t C+(basisMeterSteps C+finalPickSteps t C)))
      (fun C => max (F.maxWords C) (max (basisMeterWords C) (finalPickWords C)))) :=
  endpointOfRank (fun t C => F.rankSteps t C) (fun C => F.maxWords C) (fun t C ht => rankBodyOfSteps F valid C ht (Nat.succ_pos _))

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
