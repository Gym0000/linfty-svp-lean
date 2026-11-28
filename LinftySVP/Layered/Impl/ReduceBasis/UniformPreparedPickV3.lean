import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPickVisit
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedBasisMeter
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRankKernels

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open UniformPreparedPick (PickIn Bounded)
set_option maxRecDepth 12000

noncomputable def pickWords {m d} (B : Mat m d) (V : List (Coeff d)) (ops pk : ℕ) :=
  max (max 1 V.length.size) (Finset.univ.sup (fun i : Fin V.length => Selection.visitWords B V[i] (Pick.scanned B V ops pk i.val)))

/-- The empty table costs six instructions; otherwise the complete fold is
covered by the model charge of the same selected occurrence. -/
def pickSteps {m d} (B : Mat m d) (V : List (Coeff d)) :=
  (C5.pick B V).work + (if V=[] then 6 else 0)

theorem pickBodyIn {m d p s vp T X : ℕ} (B : Mat m d) (V : List (Coeff d)) (ops pk : ℕ)
    (hd : 0<d) (hi : 257<vp) (geo : ScoreRoom m d p s 0 T) (endAt : vp+V.length*d≤T)
    (aw : T.size≤X) (words : pickWords B V ops pk≤X) :
    FragmentIn Pick.body Pick.writes (fun u => PickIn B V p s vp u ∧ Ledger u ops pk)
      (fun u => Bounded vp d V.length u ∧ (∃ sp : ℕ, u Pick.winner.val=(sp:ℤ) ∧ CoeffAt u sp (C5.pick B V).out) ∧
        Ledger u (ops+(C5.pick B V).localOps) (max pk (C5.pick B V).peak)) ⟨pickSteps B V,T,X⟩ := by
  apply runWithSpec (SlideMemory.PhysicalRule.uniform (UniformPreparedPick.bodyU B V p s vp hi ops pk))
  rintro win fit v ⟨input,cash⟩
  let n := V.length
  let res := Pick.scanned B V ops pk
  let I (j : ℕ) (u : Memory) := (PickIn B V p s vp u ∧ Pick.Chosen u (res j).out ∧ Bounded vp d n u) ∧
    Ledger u (res j).localOps (res j).peak
  let fees := fun i : Fin n => arithmeticFee (width B+zwidth V[i])
  let ws := fun i : Fin n => Selection.visitWords B V[i] (res i.val)
  have each (i : Fin n) :
      FragmentIn Pick.step Pick.visitWrites (fun u => I i.val u ∧ u 148=(i.val:ℤ) ∧ u 149=((n-i.val:ℕ):ℤ) ∧ u 45=1)
        (I (i.val+1)) ⟨Finset.univ.sup fees,T,X⟩ := by
    have wi : ws i≤X := (Finset.le_sup (s:=Finset.univ) (f:=ws) (Finset.mem_univ i)).trans ((le_max_right ..).trans words)
    have f := Selection.visitIn B V i (res i.val) hd hi geo endAt aw wi
    have norm := f.widen (B:=⟨Finset.univ.sup fees,T,X⟩) (Finset.le_sup (f:=fees) (Finset.mem_univ i)) le_rfl le_rfl
    refine norm.retainInput (fun _ h => ⟨h.1.1,h.1.2,h.2.1⟩) ?_
    intro a b h ab out
    simp only [res,← Pick.scanned_next] at out
    exact ⟨⟨h.1.1.1.keep ab (by decide) (by decide),out.2.1,out.1⟩,out.2.2⟩
  have loop := FragmentIn.times 148 149 count Pick.step n _ T X I Pick.visitWrites (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun _ _ _ fr h =>
      ⟨UniformPreparedPick.keepK h.1 fr (by decide) (by decide),h.2.keep fr (by decide) (by decide)⟩)
    geo.bank ((le_max_left ..).trans words) each
  let a := v.update 146 0
  have fb : SameOutside {146} v a := (SameOutside.refl _ _).update (by decide : 146∈({146}:Finset ℕ)) 0
  have ia := input.keep fb (by decide) (by decide)
  have za : a 146=0 := by simp [a]
  have hx : I 0 a := ⟨⟨ia,za,Or.inl za⟩,cash.keep fb (by decide) (by decide)⟩
  have reset : Steps win (op (.const Pick.winner 0)) v a 1 :=
    constStep Pick.winner 0 (geo.bank.trans fit.1) (Nat.zero_le _)
  obtain ⟨u,j,body,_,_⟩ := loop win fit a ⟨hx,ia.ct,ia.lit.1,ia.lit.2.1⟩
  have path : Steps win Pick.body v u _ := reset.seq (body.seq (Steps.skip _ _))
  have paid := Pick.body_debit B V hd input.basisAt input.wid input.lit input.fac input.ct hi input.vecs ops pk cash
  rw [Executed.of_steps path] at paid
  exact ⟨_,_,path,paid⟩

noncomputable def finalPickWords {m d} (C : Mat m d) :=
  let f := rankFacets d C
  pickWords C f.out f.localOps f.peak

def finalPickSteps {m d} (_ : ℕ) (C : Mat m d) := pickSteps C (rankFacets d C).out

theorem pickAtRank {m r t : ℕ} (C : Mat m (r+1)) (ht : 257<t) :
    let f := rankFacets (r+1) C
    StageRuns Pick.body (fun u => PickIn C f.out t (2*(r+1)) (Rank.savedAt t m (r+1)) u ∧ Ledger u f.localOps f.peak)
      ((UniformPreparedResources.ofBounds (fun t C => finalPickSteps t C) (fun C => finalPickWords C)).budget t C) := by
  intro f
  let d := r+1
  let T := Rank.limit t m d
  have hd : 0<d := by dsimp [d]; omega
  obtain ⟨cap,hm,pitch,_,_⟩ := rankRoom (m:=m) ht hd
  have store : Rank.savedAt t m d + 2*2^d*d≤T := (Rank.work_le_limit t m d)
  have size := Nat.mul_le_mul_right d (Rank.rank_size C)
  have ending : Rank.savedAt t m d+f.out.length*d≤T := by
    change f.out.length*d≤2*2^d*d at size; omega
  have geo : ScoreRoom m d t (2*d) 0 T := ⟨cap,hm,by omega,pitch,fun i j => by
    have stop := Rank.matrix_before t i j
    omega,Or.inl rfl⟩
  have raw := pickBodyIn (X:=finalPickWords C+addressBits T+2) C f.out f.localOps f.peak hd
    (by dsimp [Rank.savedAt]; omega : 257<Rank.savedAt t m d) geo ending
    (by change T.size≤finalPickWords C+T.size+2; omega) (by change finalPickWords C≤finalPickWords C+addressBits T+2; omega)
  exact raw.runs

/-- The general basic/exact endpoint now needs only the bounded physical
rank loop on initialized target-zero entries. Both of its successors run
here with explicit data-only step and operand functions. -/
theorem endpointOfRank (rs : StepFn) (rw : WordFn)
    (rank : ∀ {m r} (t : ℕ) (C : Mat m (r+1)), 257<t →
      StageRuns Rank.body (fun v => UniformPreparedTail.RankEntry C t v ∧ v target.val=0)
        ((UniformPreparedResources.ofBounds @rs @rw).budget t C)) :
    UniformPreparedSpec.Endpoint (resources (fun t C => 5+(rs t C+(basisMeterSteps C+finalPickSteps t C)))
      (fun C => max (rw C) (max (basisMeterWords C) (finalPickWords C)))) :=
  endpointOfStages @rs (fun _ C => basisMeterSteps C) (fun t C => finalPickSteps t C) @rw (fun C => basisMeterWords C)
    (fun C => finalPickWords C) (fun t C ht => ⟨rank t C ht,basisMeterAtRank C ht,pickAtRank C ht⟩)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
