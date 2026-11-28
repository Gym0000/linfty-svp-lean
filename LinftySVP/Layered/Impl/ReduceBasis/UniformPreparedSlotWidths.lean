import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPickWidths
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedInsertListV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLayerDoneV3

/-! Bounds for scored slots, both comparisons against an occupied slot, and
the full insertion and layer-done scans. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV
open UniformVEnumIn (TableW arithmeticWords₂ enumOrigin_bound)
open private UniformPrepared.score_zero_le from LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPickWidths
open private UniformPrepared.compareArgs UniformPrepared.scoreArgs from LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedOccupied
open private Done.compareFields from LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedDoneOccupied
set_option linter.unusedSimpArgs false

def scoreCap (m d S : ℕ) := arithmeticWords₂ m d (4*S+4)
def slotCap (m d S : ℕ) := 1024*(scoreCap m d S+S+8)

theorem scoreCap_small (m d S : ℕ) : 16*(4*S+8) ≤ scoreCap m d S := UniformVEnumIn.small_le_arithmeticWords₂ ..
theorem scoreCap_origin {m d S W} (w : W≤8*S+8) : originWords m d W ≤ scoreCap m d S :=
  enumOrigin_bound (by omega)
theorem scoreCap_coeff {m d S} (z : Coeff d) (w : zwidth z ≤ 4*S+4) : coeffWords z ≤ scoreCap m d S :=
  (UniformVEnumIn.enumArithmetic_bounds (m:=m) w).2.2.2.2
theorem scoreCap_zero {m d S} (B : Mat m d) (z : Coeff d) (wb : width B≤S) (hm : 1+2*m≤S) (wz : zwidth z≤4*S+4) :
    Rational.Width (C5.score B 0 z) (scoreCap m d S) :=
  UniformPrepared.score_zero_le B z (by omega) wz (by omega)

private theorem compareCap {x y : ℚ} {K} (hK : 1≤K) (hx : Rational.Width x K) (hy : Rational.Width y K) :
    (scalarTrace Relax.compareOld (registerImage (UniformPrepared.compareArgs x y))).2.width ≤ 4*K+1 := by
  have f := scalar_image_width Relax.compareOld (UniformPrepared.compareArgs x y) hK (by
    simp only [UniformPrepared.compareArgs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨hx.num, hx.den, hy.num, hy.den⟩)
  change _ ≤ max (2*(2*K)+1) (max (2*(2*K)+1) (bits 0)) at f
  have zero : bits (0:ℤ)=0 := rfl
  omega

theorem occupiedWords_le {m d S} (B : Mat m d) (z old : Coeff d) (wb : width B≤S) (hm : 1+2*m≤S)
    (wz : zwidth z≤S) (wo : zwidth old≤S) : occupiedWords B z old ≤ slotCap m d S := by
  let K := scoreCap m d S
  have small := scoreCap_small m d S
  have kpos : 1≤K := by dsimp [K]; omega
  have x := scoreCap_zero B z wb hm (by omega)
  have comp := compareCap kpos x (scoreCap_zero B old wb hm (by omega))
  have form := scalar_image_width (Layered.block (qmov Relax.q metric)) (UniformPrepared.scoreArgs (C5.score B 0 z)) kpos (by
    simp only [UniformPrepared.scoreArgs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨Nat.zero_le _, x.num, x.den⟩)
  change _ ≤ K+1+1 at form
  have o := scoreCap_origin (m:=m) (d:=d) (S:=S) (W:=width B+zwidth z+zwidth old) (by omega)
  have c := scoreCap_coeff (m:=m) (S:=S) old (by omega)
  dsimp only [occupiedWords,blockWords,slotCap,K] at *
  omega

theorem compareBudget_le {q lo : ℚ} {K} (hK : 1≤K) (qW : Rational.Width q K) (lW : Rational.Width lo K) :
    (Done.compareBudget q lo).width ≤ 4*K+1 := by
  have f := scalar_image_width Done.compareText (Done.compareFields q lo) hK (by
    simp only [Done.compareFields,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨qW.num, qW.den, lW.num, lW.den⟩)
  change _ ≤ max (max (2*(2*K)+1) (bits 0)) (2*(2*K)+1) at f
  change (scalarTrace _ _).2.width ≤ _
  have zero : bits (0:ℤ)=0 := rfl
  omega

theorem hitWords_le {m d S} (B : Mat m d) (z : Coeff d) (lo : ℚ) (ops pk : ℕ) (wb : width B≤S)
    (hm : 1+2*m≤S) (zw : zwidth z≤S) (lw : Rational.Width lo (scoreCap m d S)) (ow : ops.size≤S) (pw : pk.size≤S) :
    Done.hitWords B z lo ops pk ≤ slotCap m d S := by
  have price := priceWords_le (m:=m) z (width B) ops pk wb zw ow pw
  have mono := UniformVEnumIn.arithmeticWords₂_mono (m:=m) (d:=d) (by omega : S≤4*S+4)
  have org := scoreCap_origin (m:=m) (d:=d) (S:=S) (W:=width B+zwidth z) (by omega)
  have kpos : 1 ≤ scoreCap m d S := (by omega : 1 ≤ 16*(4*S+8)).trans (scoreCap_small m d S)
  have comp := compareBudget_le kpos (scoreCap_zero B z wb hm (by omega)) lw
  dsimp only [Done.hitWords,slotCap,scoreCap] at *
  omega

theorem fold_prefix_bills {α β} (f : β → α → Run β) (xs : List α) (st : Run β) (k : ℕ) :
    let pre := (xs.take k).foldl (fun r x => r >>= fun v => f v x) st
    let all := xs.foldl (fun r x => r >>= fun v => f v x) st
    pre.localOps ≤ all.localOps ∧ pre.peak ≤ all.peak := by
  let step := fun (r : Run β) x => r >>= fun v => f v x
  let pre := (xs.take k).foldl step st
  have full : xs.foldl step st = (xs.drop k).foldl step pre := by
    rw [show pre = (xs.take k).foldl step st from rfl,← List.foldl_append,List.take_append_drop]
  change pre.localOps ≤ (xs.foldl step st).localOps ∧ pre.peak ≤ (xs.foldl step st).peak
  rw [full]
  exact List.foldlRecOn (motive := fun (r : Run β) => pre.localOps≤r.localOps ∧ pre.peak≤r.peak)
    _ _ ⟨le_rfl,le_rfl⟩ (fun _ h _ _ => ⟨h.1.trans (Nat.le_add_right ..),h.2.trans (le_max_left ..)⟩)

theorem doneWords_le {m r S} (B : Mat m (r+1)) (A : Table (r+1)) (lo : ℚ) (ops pk : ℕ)
    (wb : width B≤S) (hm : 1+2*m≤S) (tab : TableW A S) (size : A.size.size≤S)
    (lw : Rational.Width lo (scoreCap m (r+1) S))
    (ow : (ops+(layerDone B A lo).localOps).size≤S) (pw : (max pk (layerDone B A lo).peak).size≤S) :
    doneWords B lo A ops pk ≤ slotCap m (r+1) S := by
  apply max_le
  · unfold slotCap; omega
  · apply Finset.sup_le
    intro j _
    let t := Layer.donePrefix B lo A ops pk j.val
    have mono := fold_prefix_bills (Layer.doneAction B lo) A.toList (⟨true,ops,[],pk⟩ : Run Bool) j.val
    have full : A.toList.foldl (fun r x => r >>= fun v => Layer.doneAction B lo v x) (⟨true,ops,[],pk⟩ : Run Bool) =
        Layer.donePrefix B lo A ops pk A.size := by unfold Layer.donePrefix; rw [show A.size=A.toList.length from rfl,List.take_length]
    change t.localOps≤_ ∧ t.peak≤_ at mono
    rw [full,(Layer.done_model B lo A ops pk)] at mono
    have o := (Nat.size_le_size mono.1).trans ow
    have p := (Nat.size_le_size mono.2).trans pw
    change Done.itemWords B lo A[j] t.localOps t.peak ≤ _
    cases e : A[j] with
    | none => change max 2 t.localOps.size ≤ _; unfold slotCap; omega
    | some y =>
      rcases y with ⟨z,b⟩
      have hit := hitWords_le B z lo t.localOps t.peak wb hm (tab z (UniformVEnumIn.mem_tableValues A j e)) lw o p
      exact max_le (by unfold slotCap; omega) hit

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
