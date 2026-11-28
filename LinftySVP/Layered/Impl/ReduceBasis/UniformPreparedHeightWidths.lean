import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedMeterWidths
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLedgerWidths
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedHeightV3

/-! Height's binary search ranges over integer values. Its width pays
only their bit lengths, including for every midpoint and square. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV Preprocessing FasterSVP.GDD26
open UniformPreparedScore (wq)
open ModelWidths (nat_size_add)
open private UniformPrepared.ceilOps UniformPrepared.ceilState UniformPrepared.fuelOps UniformPrepared.bumpState
  from LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedHeightFuel
set_option linter.unusedSimpArgs false

theorem rootWords_linear (x : ℕ) : rootWords x ≤ 2*(x.size+5)+4 := by
  have twice := Encoding.natSize_mul_le 2 x
  have unit : (2:ℕ).size=2 := rfl
  have three : (3:ℕ).size=2 := rfl
  have two := nat_size_add (2*x) 3
  have cap : (2*x+3).size≤x.size+4 := by omega
  apply max_le
  · have := nat_size_add x 2; omega
  · apply Finset.sup_le
    rintro ⟨i,j⟩ _
    have run := scalar_image_width Height.rootStep
      [(44,0),(45,1),(46,2),(53,(i.val:ℤ)),(54,(j.val:ℤ)),(114,(x:ℤ))] (W:=x.size+4) (by omega) (by
        intro rz hz
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
        · exact Nat.zero_le _
        · change 1≤_; omega
        · change 2≤_; omega
        · exact ((Nat.size_le_size i.isLt.le).trans cap)
        · exact ((Nat.size_le_size j.isLt.le).trans cap)
        · change x.size ≤ _; omega)
    exact run.trans (by
      change max (2*(x.size+4+1)+1+1) (2*(x.size+4+1)+1+1)+1+1 ≤ _
      omega)

def fuelWordCap (d G : ℕ) := 8*(Height.sumLimit d G+G+8)

theorem heightFuelWords_le {m r G} (B : Mat m (r+1)) (sq : ∀ j, Rational.Width (gsSq B j) G) :
    heightFuelWords B ≤ fuelWordCap (r+1) G := by
  let a := ∑ j,gsSq B j
  let b := gsSq B (Fin.last r)
  let q := a/b
  let S := Height.sumLimit (r+1) G
  let W := S+G+2
  have hA : Rational.Width a S := by
    simpa only [a,S,Height.sumLimit,qsum_full] using width_sum _ sq (r+1) le_rfl
  have hB := sq (Fin.last r)
  have hQ : Rational.Width q (S+G) := UniformVEnumIn.width_div hA hB
  have nneg (j : Fin (r+1)) : 0≤gsSq B j := by unfold gsSq normSq; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have cc := (UniformVEnumIn.ceil_div_bits (div_nonneg (Finset.sum_nonneg (fun j _ => nneg j)) (nneg _)) hQ).2.2
  have cw := scalar_image_width (Layered.block UniformPrepared.ceilOps)
    [(44,0),(112,q.num),(113,(q.den:ℤ))] (W:=W) (by dsimp [W]; omega) (by
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨Nat.zero_le _, hQ.num.trans (by dsimp [W]; omega), hQ.den.trans (by dsimp [W]; omega)⟩)
  have bw := scalar_image_width (Layered.block UniformPrepared.fuelOps)
    [(45,1),(230,(⌈q⌉₊.sqrt:ℤ))] (W:=W) (by dsimp [W]; omega) (by
      intro rz hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · change 1 ≤ _; dsimp [W]; omega
      · exact ((Nat.size_le_size (Nat.sqrt_le_self _)).trans cc).trans (by dsimp [W]; omega))
  have aw := wq_le_twice hA
  have bW : wq b≤2*G := wq_le_twice hB
  have root := rootWords_linear ⌈q⌉₊
  change _ ≤ W+1+1 at cw
  change _ ≤ W+1+1+1 at bw
  change max (2*max (wq a) (wq b)+1)
    (max (scalarTrace _ _).2.width (max (rootWords ⌈q⌉₊) (scalarTrace _ _).2.width)) ≤ 8*(S+G+8)
  change (scalarTrace (Layered.block UniformPrepared.ceilOps) (UniformPrepared.ceilState q)).2.width ≤ _ at cw
  change (scalarTrace (Layered.block UniformPrepared.fuelOps) (UniformPrepared.bumpState ⌈q⌉₊)).2.width ≤ _ at bw
  dsimp only [W,q,a,b] at cw bw cc root aw bW ⊢
  omega

theorem heightWords_linear {m r} (B : Mat m (r+1)) (rk : FullColRank B) :
    let G := gramWordCap m (r+1) (ShortPage.gramData B)
    heightWords B ≤ max (gramAllowance m G)
      (max (2*Height.sumLimit (r+1) G+1) (fuelWordCap (r+1) (SlideVolume.volumeWidth B))) := by
  have gram := gramWords_linear B rk
  apply max_le_max
  · dsimp only [gramAllowance]; gcongr
  · apply max_le_max
    · dsimp only [Height.sumLimit]; gcongr
    · exact heightFuelWords_le B (fun j => (SlideVolume.operands B rk j).2.1)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
