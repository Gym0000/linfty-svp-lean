import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumMetric
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumControl
import LinftySVP.Layered.Impl.ReduceBasis.MVFaceBorrow

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
set_option maxRecDepth 12000

theorem faceVisitU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (i : Fin V.length)
    (p s tp vp : ℕ) (r : Run (ℚ × Coeff d)) :
    Fragment Face.visit Face.visitWrites
      (fun a => Face.Input B t V p s tp vp a ∧ a 136=(i.val : ℤ) ∧ Face.Selected r.out a ∧ MV.Ledger a r.localOps r.peak)
      (fun b => Face.Selected (Face.absorb B t r V[i]).out b ∧
        MV.Ledger b (Face.absorb B t r V[i]).localOps (Face.absorb B t r V[i]).peak) := by
  apply Path.fragment (fun a h => Face.visit_path B t V i h.1 h.2.1 r h.2.2.1 h.2.2.2)
  intro a h
  let z := V[i]
  let sp := vp+i.val*d
  let os : Ops := [.mul 138 136 rank,.add 138 facets 138]
  let b j := evalBlock os (a j)
  have first : Path (block os) a b := by
    apply Path.block (det := by simp [os,Named.Op.lower])
    intro l j
    have rk v : a v 161=(d : ℤ) := (h v).1.matrix.columns
    have fp v : a v 166=(vp : ℤ) := (h v).1.listPtr
    simp [os,rank,facets,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,rk,fp,(h l).2.1,(h j).2.1]
  have ab j : SameOutside {138} (a j) (b j) := evalBlock_frame (by simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress])
  have ptr j : b j 138=(sp : ℤ) := by
    have rk : a j 161=(d : ℤ) := (h j).1.matrix.columns
    have fp : a j 166=(vp : ℤ) := (h j).1.listPtr
    simp [b,os,sp,rank,facets,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,rk,fp,(h j).2.1]
  have hb j := (h j).1.keep ((ab j).mono (by decide))
  obtain ⟨c,score,bc,q⟩ := Path.run (ratioU B t z target 138 p s tp sp (by decide) (by decide)) b
    (fun j => ⟨(hb j).matrix,(hb j).point,(hb j).vecs i,(hb j).pointPtr,ptr j,(hb j).literals⟩)
  have hc j := (hb j).keep ((bc j).mono (by decide))
  obtain ⟨e,meter,ce,wide⟩ := Path.run (UniformPreparedPick.coeffWidthU 138 (by decide) (by decide) sp z) c
    (fun j => ⟨(hc j).literals,(hc j).matrix.columns,(bc j 138 (by decide)).trans (ptr j),(hc j).vecs i⟩)
  let E := locals 112 ∪ {138,139}
  have ae j : SameOutside E (a j) (e j) :=
    (((ab j).mono (by decide : _⊆E)).trans ((bc j).mono (by decide))).trans ((ce j).mono (by decide))
  have he j := (h j).1.keep ((ae j).mono (by decide))
  have rq j := keepPair (ce j) (by decide) (by decide) (q j)
  have best j := (h j).2.2.1.keep (ae j) (by decide) (by decide) (by decide) (by decide)
  have money j := (h j).2.2.2.keep (ae j) (by decide) (by decide)
  let tail := seqs [block [.add widthArg wb wt,.add widthArg widthArg 139],charge,Face.chooseCode]
  let ratio := faceRatio B t z
  obtain ⟨u,closing⟩ := scalarPath tail [(152,width B),(153,pwidth t),(139,zwidth z),(44,0),(46,2),
      (216,r.localOps),(217,r.peak),(132,r.out.1.num),(133,r.out.1.den),(108,ratio.num),(109,ratio.den),(138,sp)] e
    (by change (Scalar.check _ ([152,153,139,44,46,216,217,132,133,108,109,138] : List ℕ).toFinset).isSome=true; decide +kernel) (fun j => ⟨(he j).basisWidth,(he j).pointWidth,wide j,(he j).literals.1,(he j).literals.2.2,
      (money j).1,(money j).2,(best j).ratioVal.num,(best j).ratioVal.den,(rq j).num,(rq j).den,
      (ce j 138 (by decide)).trans ((bc j 138 (by decide)).trans (ptr j)),trivial⟩)
  exact ⟨_,first.seq (score.seq (meter.seq closing))⟩

/-- Includes membership of the returned borrowed vector in the input list
(or the null sentinel), even when multiple occurrences have equal scores. -/
theorem faceU {m d} (B : Mat m d) (t : Point m) (V : List (Coeff d)) (p s tp vp ops pk : ℕ) :
    Fragment Face.body Face.writes (fun a => Face.Input B t V p s tp vp a ∧ MV.Ledger a ops pk)
      (fun b => Face.Selected (C5.face B t V).out b ∧ MV.Ledger b (ops+(C5.face B t V).localOps)
        (max pk (C5.face B t V).peak) ∧ Face.Borrow vp d V.length b) := by
  let res := Face.scanned B t V ops pk
  let I (k : ℕ) (u : Memory) := Face.Input B t V p s tp vp u ∧ Face.Selected (res k).out u ∧
    MV.Ledger u (res k).localOps (res k).peak
  have stable k {a b : Memory} (fr : SameOutside (cursors 136 137) a b) (v : I k a) : I k b :=
    ⟨v.1.keep (fr.mono (by decide)),v.2.1.keep fr (by decide) (by decide) (by decide) (by decide),
      v.2.2.keep fr (by decide) (by decide)⟩
  have visit (i : Fin V.length) : Fragment Face.visit Face.visitWrites
      (fun u => I i.val u ∧ u 136=(i.val : ℤ) ∧ u 137=((V.length-i.val : ℕ) : ℤ) ∧ u 45=1) (I (i.val+1)) := by
    apply SlideCount.retain ((faceVisitU B t V i p s tp vp (res i.val)).weaken
      (fun _ h => ⟨h.1.1,h.2.1,h.1.2⟩) (fun _ => id)) (by rfl)
    intro a b h fr v
    exact ⟨h.1.1.keep (fr.mono Face.visit_sub),by simpa only [res,Face.scanned_next] using v⟩
  have lp := UniformSupport.times 136 137 count Face.visit V.length I Face.visitWrites (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (fun k _ _ => stable k) visit
  let os := qset Face.ratio 0 ++ [.const Face.winner 0]
  let P (a : Memory) := Face.Input B t V p s tp vp a ∧ MV.Ledger a ops pk
  have ini : Fragment (block os) Face.writes P (fun b => I 0 b ∧ b count.val=(V.length : ℤ) ∧ b 44=0 ∧ b 45=1) := by
    apply Fragment.uniformBlock (det := by simp [os,qset,Named.Op.lower])
    · intros; rfl
    · intro a h
      let b := evalBlock os a
      have fr : SameOutside {132,133,134} a b := evalBlock_frame (by simp [os,qset,Face.ratio,Face.winner,writesIn,Named.Op.lower,bank,Op.writeAddress])
      have f := fr.mono (by decide : _ ⊆ Face.writes)
      have k := h.1.keep f
      have old : Face.Selected ((0,0) : ℚ × Coeff d) b := by
        refine ⟨?_,0,?_,Or.inl ⟨rfl,rfl⟩⟩
        · constructor <;> simp [b,os,qset,Face.ratio,Face.winner,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
        · simp [b,os,qset,Face.ratio,Face.winner,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply]
      exact ⟨f,⟨k,old,h.2.keep fr (by decide) (by decide)⟩,k.listLen,k.literals.1,k.literals.2.1⟩
  have bounded := ini.seq ((SlideCount.retain lp (by decide : _⊆Face.writes) (fun _ _ _ _ v => v)).seq (SlideSwitch.skip _ _))
  apply (UniformPreparedPick.both (t := Face.body) bounded (Q := fun b => Face.Borrow vp d V.length b) ?_).weaken (fun _ => id) ?_
  · intro a h
    obtain ⟨b,f,fr,_⟩ := Face.body_path B t V h.1 ops pk h.2
    obtain ⟨c,g,out⟩ := Face.body_borrow h.1
    obtain ⟨W,st⟩ := f
    obtain ⟨_,go,_⟩ := st W.window W.fits_window
    exact ⟨b,⟨W,st⟩,fr,g.memory go ▸ out⟩
  · intro b v
    exact ⟨by simpa only [res,Face.scanned_full] using v.1.2.1,
      by simpa only [res,Face.scanned_full] using v.1.2.2,v.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformVEnum
