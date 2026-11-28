import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveTrace
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSizeDegree

/-! A dimension-sensitive bound on the actual primal and reversed-dual
oracle matrices throughout the inner loop and on its final projection. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 C5.Widths Preprocessing FasterSVP.GDD26 SlideGramSize
open private C5.ColumnBound C5.SlideState C5.columnBound_mono from LinftySVP.Layered.Proofs.C5.Cost

theorem reverse_dual_power {m d x e} (hx : 2 ≤ x) (B : Mat m d) (rank : FullColRank B)
    (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^e) : width (reverseDual B) ≤ x^(e+40) := by
  have b := Common.input B
  have dual := b.mul (b.transpose.mul b).inv
  rw [←dual_formula B rank] at dual
  have same : reverseDual B=(C5.dual B).submatrix id Fin.rev := by
    ext i j; simp [reverseDual,tabulate_eq]
  rw [same]
  apply common_width (k := e+24) hx (dual.select id Fin.rev) hm hd
  unfold inverseWidth
  c5_matrix_bound hx

theorem record_width {m d k x e} (hx : 2 ≤ x) (B : Mat m d) (rank : FullColRank B)
    (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ x^e) {Q : Query}
    (record : MoveRecord (@exactMV) B (2*width B+(SlideInner.bitsOfVolume B k+1)*((d+3)*(2*d+1))) Q) :
    width Q.basis ≤ x^(e+156) := by
  obtain ⟨U,i,len,dual,st,inside,rfl⟩ := record
  obtain ⟨p,_,eq,cap⟩ := SlideVolume.prefixInteger B rank (Nat.sub_le d k)
  have f : SlideInner.bitsOfVolume B k+1 ≤ 6*width B*d+2 := by
    have size := Nat.size_le.mpr (cap.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _)))
    unfold SlideInner.bitsOfVolume
    rw [eq,Rat.num_natCast,Int.natAbs_natCast]
    omega
  have height : 2*width B+(SlideInner.bitsOfVolume B k+1)*((d+3)*(2*d+1)) ≤ x^(e+20) := by
    calc
      _ ≤ 2*width B+(6*width B*d+2)*((d+3)*(2*d+1)) := by gcongr
      _ ≤ _ := by c5_matrix_bound hx
  have cur : width (applyChange B U) ≤ x^(e+68) := by
    simpa only [Nat.max_eq_right (show e≤e+20 by omega),Nat.add_assoc] using ((change_power hx B rank U hm hd wb (C5.columnBound_mono st.2 height)).1)
  have full := fullColRank_mul_intMatrix B rank U st.1
  have block := block_power hx _ full hm hd cur i len inside
  cases dual with
  | false => exact raise hx block (by omega)
  | true => exact reverse_dual_power hx _ (block_rank _ full i len inside) hm (show len ≤ x by omega) block

theorem all_query_widths {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    ∀ Q ∈ (shortVia (@exactMV) B k).calls,
      Q.rows=a.n ∧ Q.rank ≤ a.n ∧ width Q.basis ≤ (scale a)^618 ∧ width Q.basis ≤ (a.n+a.S+2)^721 := by
  intro B k Q hit
  obtain ⟨hq,hk,kd⟩ := block_range large
  have shape := (SlideHistory.shortBound (@exactMV) B k).shape Q hit
  have w : width Q.basis ≤ (scale a)^618 := by
    rw [SlideShort.model] at hit
    rcases List.mem_append.mp hit with inner|last
    · have record := slide_records (@exactMV) B (projected_rank reach j) hq hk (mv_exact _) Q inner
      exact record_width (two a) B (projected_rank reach j) (dimension a) ((Nat.sub_le ..).trans (dimension a))
        (projected_power reach j) record
    · obtain rfl := List.mem_singleton.mp last
      exact raise (two a) (suffix_widths reach j large).1 (by decide)
  let x := a.n+a.S+2
  have constant : 2^618 ≤ x^103 := by
    calc
      _ = (2^6)^103 := pow_mul 2 6 103
      _ ≤ _ := Nat.pow_le_pow_left (by (dsimp [x]; omega)) _
  refine ⟨shape.1,(shape.2.trans (max_le (Nat.sub_le ..) (kd.trans (Nat.sub_le ..)))),w,w.trans ?_⟩
  calc
    (scale a)^618 ≤ (2*x)^618 := Nat.pow_le_pow_left (scale_linear a) _
    _ ≤ x^103*x^618 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ constant
    _ = x^721 := (pow_add x 103 618).symm

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
