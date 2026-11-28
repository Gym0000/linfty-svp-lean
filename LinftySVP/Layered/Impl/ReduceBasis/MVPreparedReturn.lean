import LinftySVP.Layered.Impl.ReduceBasis.MVRankResult

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pick
open Algorithm Structured Kit C5 ArrayKernel MVTrace
set_option maxRecDepth 12000

/-- The private mapping frame and its register 255 remain live during the
entire prepared oracle. Its last width measurement is still in 152. -/
def preparedWrites (p m d : ℕ) :=
  (Finset.Ico 10 249 ∪ {ctl}) ∪ Rank.inWindow p m d

theorem prepared_return {m d p : ℕ} (B : Mat m d) (v : Memory) (mat : BasisAt B p (2*d) v)
    (arena : v MV.arena.val=(Rank.savedAt p m d : ℤ)) :
    let t := C5.svpPrepared B
    ∃ u, Physical prepared v u ∧ SameOutside (preparedWrites p m d) v u ∧
      (∃ sp : ℕ, u winner.val=(sp : ℤ) ∧ CoeffAt u sp t.out) ∧ Ledger u t.localOps t.peak ∧
      u wb.val=(C5.width B : ℤ) ∧ u rank.val=(d : ℤ) ∧ Literals u := by
  intro result
  have hp := mat.above
  obtain ⟨a,b,boot,start,vb,lit,cash⟩ := Face.init_path v
  let t := C5.rankFacets d B
  let sv := Rank.savedAt p m d
  obtain ⟨c,rank,bc,_,_,packed,billed,matC,litC,facets,count⟩ := Rank.body_path Filter.body_correct B (mat.keepBank vb (by decide) (by decide)) lit
    ((vb _ (by decide)).trans arena) 0 0 cash
  obtain ⟨e,measure,ce,width⟩ := basisWidth_path B p (2*d) c matC litC
  have high : 257< sv := by dsimp [sv,Rank.savedAt]; omega
  have raw := packed.keep ce (by
    intro j hit; have lo := (Finset.mem_Ico.mp hit).1; change sv≤j at lo
    exact fun x => by have := (Finset.mem_Ico.mp ((show widthWrites⊆Face.bankArea by decide) x)).2; omega)
  have paid : Ledger e t.localOps t.peak := by simpa [t] using billed.keep ce (by decide) (by decide)
  obtain ⟨u,select,eu,ans,charges⟩ := body_path B t.out (matC.keepBank ce (by decide) (by decide)) width
    (local_literals (ce.mono (by decide : widthWrites⊆locals 153)) litC) ((ce _ (by decide)).trans facets) ((ce _ (by decide)).trans count) high raw _ _ paid
  let regs : Finset ℕ := Finset.Ico 10 249 ∪ {ctl}
  have sub {D : Finset ℕ} (incl : D⊆regs) : D⊆preparedWrites p m d :=
    incl.trans Finset.subset_union_left
  have bound : Rank.bodyWrites p m d⊆preparedWrites p m d :=
    Finset.union_subset_union (by decide : Rank.endRegs⊆regs) (by rfl)
  have frame := (((vb.mono (sub (by decide))).trans (bc.mono bound)).trans
    (ce.mono (sub (by decide)))).trans (eu.mono (sub (by decide)))
  refine ⟨u,boot.seq (start.seq ((rank.seq (measure.seq (select.seq (Physical.skip _)))).seq (Physical.skip _))),
    frame,?_,?_,(eu _ (by decide)).trans width,(eu _ (by decide)).trans ((ce _ (by decide)).trans matC.columns),
    local_literals (eu.mono (by decide : writes⊆locals 256)) (local_literals (ce.mono (by decide : widthWrites⊆locals 153)) litC)⟩
  · simpa only [result,prepared_model,t] using ans
  · simpa only [result,prepared_model,t] using charges

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Pick
