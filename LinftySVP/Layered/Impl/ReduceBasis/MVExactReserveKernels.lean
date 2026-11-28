import LinftySVP.Layered.Impl.ReduceBasis.MVExactReserveChildren
import LinftySVP.Layered.Impl.ReduceBasis.Kern3Bounds

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5

/-- Endpoints of the rectangular numerical kernels at a working cursor.
An invoked install places its first buffer after its own 96-word frame. -/
private theorem numerical_slice {m d u v k : ℕ} (q W : ℕ)
    (hu : u ≤ m+d) (hv : v ≤ m+d) (hk : k ≤ m+d) :
    Kern3.addressTop q u v ≤ q + reserveSlice m d W ∧
    SlideBlock.limit q u v k ≤ q + reserveSlice m d W ∧
    SlideInstall.ceiling (SlideInstall.bufferStart (q+96) u v) u v ≤ q + reserveSlice m d W := by
  let x := m+d+2
  have pool : 96+54*x^2+5 ≤ reserveSlice m d W := by
    apply le_trans _ (reserve_local_cells m d W)
    dsimp only [x]; ring_nf; omega
  have l := SlideInstall.lllEnd q hu hv
  have c : LLL.cacheBase q u v ≤ LLL.limit q u v := Nat.le_add_right .. 
  have b := SlideInstall.blockEnd q hu hv hk
  have f := SlideInstall.buffers_le (q+96) hu hv
  have a := SlideInstall.ceiling_le (SlideInstall.bufferStart (q+96) u v) hu hv
  dsimp only [x] at pool
  refine ⟨max_le (by omega) (by omega), by omega, by omega⟩

/-- The projected block and dual use the cursor after the nine allocations.
The child install, return, combine, embed and tidy reuse the committed cursor.
The rank-zero numerical cache still has five descriptor words. -/
theorem reserve_visit_kernels {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    (hp : 257<p) {j : ℕ} (hj : j<d) {q : ℕ}
    (site : q=visitWork p B j ∨ q=visitNode p B (j+1))
    {u v k : ℕ} (hu : u ≤ m+d) (hv : v ≤ m+d) (hk : k ≤ m+d) :
    Kern3.addressTop q u v ≤ reserveTop p B ∧ SlideBlock.limit q u v k ≤ reserveTop p B ∧
      SlideInstall.ceiling (SlideInstall.bufferStart (q+96) u v) u v ≤ reserveTop p B := by
  have room : q+reserveSlice m d (width B) ≤ reserveTop p B := by
    rcases site with rfl|rfl
    · have v := reserve_visit_work_room p B ad hp hj
      omega
    · have v := reserve_frontier_room p B ad hp (j := j+1) (by omega)
      omega
  obtain ⟨lll,block,install⟩ := numerical_slice q (width B) hu hv hk
  exact ⟨lll.trans room,block.trans room,install.trans room⟩

private theorem fuel_cells (m d W : ℕ) :
    4*(6*W*d*d+2) ≤ reserveSlice m d W := by
  let x := m+d+2
  have c : 4*(6*W*d*d+2) ≤ x^8*(W+2) := by dsimp only [x]; ring_nf; omega
  have grow := Nat.pow_le_pow_right (by dsimp [x]; omega : 0<x) (by decide : 8≤40)
  exact c.trans ((Nat.mul_le_mul_right _ grow).trans (Nat.le_mul_of_pos_left _ (by positivity : 0<3^d)))

/-- The initial LLL also uses its real potential fuel on the address side. -/
theorem reserve_start_required {m d} (p : ℕ) (B : Mat m d) (ad : SlideOracleV2.Admissible B)
    (hp : 257<p) :
    Kern3.requiredTop (firstScratch (p+2*m*d) d) B ≤ reserveTop p B := by
  let q := firstScratch (p+2*m*d) d
  let s := reserveSlice m d (width B)
  have zeroRoom : q + 5*_ + 10*s ≤ reserveTop p B := reserve_frontier_room p B ad hp (j := 0) (Nat.zero_le d)
  have addr := (numerical_slice (m := m) (d := d) (k := 0) q (width B)
    (Nat.le_add_right m d) (Nat.le_add_left d m) (Nat.zero_le _)).1
  apply Kern3.requiredTop_of_fuel_bound B ad.independent (addr.trans (by omega))
  have fuel : 4*(6*width B*d*d+2) ≤ s := fuel_cells ..
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
