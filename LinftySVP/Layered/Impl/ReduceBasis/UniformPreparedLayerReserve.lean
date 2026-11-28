import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRankControlWidths
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedInsertWidths

/-! One invariant covers the widths for the actual stopped layer trace and
the vectors it returns. The final tick has already billed the empty tail.
No incoming-ledger premise is needed at the empty physical loop. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV Preprocessing FasterSVP.GDD26
open UniformVEnumIn (TableW)
open ModelWidths

theorem repeat_reserve {m r x W} (B : Mat m (r+1)) (rk : FullColRank B) (V : List (Coeff r)) (facets : Facets (initCols B) V)
    (hx : 4≤x) (hw : 1≤W) (hm : m≤x) (hd : r+1≤x) (wb : width B≤W) (k : ℕ) (st : Layers.Model r)
    (fuel : st.index+k≤layerFuel B) (cap : st.table.size=2^(r+1)) (valid : TableW st.table (dataReserve x W))
    (funds : 0<k →
      let t := C5.layers B V k st.index st.table
      (st.ops+t.localOps).size≤ledgerWords x W ∧ (max st.peak t.peak).size≤ledgerWords x W) :
    let out := (C5.layers B V k st.index st.table).out
    Layers.repeatWords₂ B V k st ≤ wordReserve x W ∧ TableW out (dataReserve x W) ∧ out.size=2^(r+1) := by
  let S := dataReserve x W
  let X := wordReserve x W
  let L := ledgerWords x W
  obtain ⟨base,led,_,_⟩ := scale_basics hx hw
  obtain ⟨slot,extra,envelope⟩ := scale_words (m:=m) hx hw hm hd
  have tiny : S≤X := (by omega : S≤32*(S+8)).trans extra
  have basic : W≤S ∧ 1+2*m≤S ∧ r+1≤S := by dsimp only [S]; omega
  have sizeA : (2^(r+1)).size≤S := by rw [Nat.size_pow]; dsimp only [S]; omega
  have fsz : (layerFuel B).size≤S := (control_words B rk _ le_rfl hx hw hm hd wb).2.2.2
  induction k generalizing st with
  | zero => exact ⟨(basic.1.trans' hw).trans tiny,valid,cap⟩
  | succ k ih =>
    let i := st.index
    let A := st.table
    let q := Layers.test B st
    let lo := Layer.lowerValue B i
    let en := Layer.neighborResult B V i
    let ins := Layer.inserted B V i A
    let tail := C5.layers B V k (i+1) ins.out
    let tot := C5.layers B V (k+1) i A
    have hi : i≤layerFuel B := by dsimp only [i]; omega
    have hkw := (Nat.size_le_size (by omega : k+1≤layerFuel B)).trans fsz
    obtain ⟨th,loW,front,ix⟩ := control_words B rk i hi hx hw hm hd wb
    obtain ⟨o,p⟩ := funds (Nat.succ_pos k)
    change (st.ops+tot.localOps).size≤L at o
    change (max st.peak tot.peak).size≤L at p
    have done (oq : (st.ops+q.localOps).size≤L) (pq : (max st.peak q.peak).size≤L) :
        doneWords B lo A st.ops st.peak ≤ X :=
      (doneWords_le B A lo _ _ (wb.trans basic.1) basic.2.1 valid (cap ▸ sizeA) loW
        (oq.trans led) (pq.trans led)).trans slot
    cases stop : q.out with
    | true =>
      have eq : tot=⟨A,q.localOps,[],q.peak⟩ := Layer.stop_model B V A i k stop
      change _≤X ∧ TableW tot.out S ∧ tot.out.size=_
      rw [eq] at o p ⊢
      have doneW := done o p
      refine ⟨?_,valid,cap⟩
      change (Layers.test B st).out=true at stop
      simp only [Layers.repeatWords₂,Layers.iterationWords₂,stop,ite_true]
      dsimp only [i,A,lo] at th doneW
      omega
    | false =>
      have eq : tot=⟨tail.out,q.localOps+en.localOps+ins.localOps+tail.localOps,
          en.calls++ins.calls++tail.calls,max (max (max q.peak en.peak) ins.peak) tail.peak⟩ :=
        Layer.go_model B V A i k stop
      rw [eq] at o p
      dsimp only at o p
      have oq : (st.ops+q.localOps).size≤L := (Nat.size_le_size (by omega)).trans o
      have pq : (max st.peak q.peak).size≤L := (Nat.size_le_size (by omega)).trans p
      have doneW := done oq pq
      let startOps := st.ops+q.localOps
      let startPk := max st.peak q.peak
      have enW := (reachable_enum_words B rk V facets i hi startOps startPk hx hm hd wb oq pq).trans envelope
      have new (z) (hz : z∈en.out) : zwidth (Layer.joinedVector z i)≤S := by
        rw [joined_width]; exact joined_reserve B rk V facets i hi hx hw hm hd wb hz
      have zlen := (Nat.size_le_size (enumListLength (initCols B) (Layer.targetValue B i) V))
      rw [Nat.size_pow] at zlen
      have insO : (startOps+en.localOps+ins.localOps).size≤S :=
        ((Nat.size_le_size (by dsimp only [startOps]; omega)).trans o).trans led
      have insP : (max (max startPk en.peak) ins.peak).size≤S :=
        ((Nat.size_le_size (by dsimp only [startPk]; omega)).trans p).trans led
      have inserts := (insertWords_le B A i (startOps+en.localOps) (max startPk en.peak) en.out
        (wb.trans basic.1) basic.2.1 basic.2.2 valid new ix (cap ▸ sizeA) (zlen.trans basic.2.2) insO insP).trans slot
      have updated := insertPrefix_table B A i 0 0 en.out valid new en.out.length le_rfl
      rw [insertPrefix_full] at updated
      let st' := Layers.after B V k st
      have bills (on : 0<k) : (st'.ops+tail.localOps).size≤L ∧ (max st'.peak tail.peak).size≤L := by
        change (startOps+en.localOps+ins.localOps+Walk.lastFee k+tail.localOps).size≤L ∧
          (max (max (max startPk en.peak) ins.peak) tail.peak).size≤L
        simp only [Walk.lastFee,ite_eq_right (Nat.ne_of_gt on),Nat.add_zero,startOps,startPk,Nat.add_assoc,max_assoc] at o p ⊢
        exact ⟨o,p⟩
      obtain ⟨recW,finalT,finalSize⟩ := ih st' (by change st.index+1+k≤_; omega) (updated.2.trans cap) updated.1 bills
      change _≤X ∧ TableW tot.out S ∧ tot.out.size=_
      rw [eq]
      refine ⟨?_,finalT,finalSize⟩
      have wall : (width B).size≤X := (UniformVEnumIn.size_le_self _).trans ((wb.trans basic.1).trans tiny)
      have nextW : layerNextWords₂ B V i k A startOps startPk ≤ X := by
        change max (max (childStartWords B i) (max _ (width B).size)) (max (insertWords B A i (startOps+en.localOps) (max startPk en.peak) en.out)
          (max 1 (max i.size (max (k+1).size (startOps+en.localOps+ins.localOps).size)))) ≤ X
        omega
      change (Layers.test B st).out=false at stop
      simp only [Layers.repeatWords₂,Layers.iterationWords₂,stop,Bool.false_eq_true,ite_false]
      dsimp only [i,A,lo,startOps,startPk,q,st'] at th doneW nextW recW
      omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
