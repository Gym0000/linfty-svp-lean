import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInCVPModel
import LinftySVP.Layered.Impl.ReduceBasis.SlideVolumeWidthsV2
import LinftySVP.Layered.Proofs.C5.WorkBitsVoronoi

/-! The ledger stores a count, so its operand width is the bit length of
the count. For arbitrary full-rank inputs the geometric layer cap is allowed
to be exponential in the input width. Its bit length is linear. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.ModelWidths
open Algorithm Kit C5 MV Preprocessing FasterSVP.GDD26
open private C5.parity_radius from LinftySVP.Layered.Proofs.C5.Voronoi
open private C5.block_gs C5.gs_positive from LinftySVP.Layered.Proofs.C5.Slide
open private C5.prepared_scan C5.Scan.peak from LinftySVP.Layered.Proofs.C5.Cost
open private C5.WorkBits.scan_words from LinftySVP.Layered.Proofs.C5.WorkBitsVoronoi

theorem nat_size_add (a b : ℕ) : (a+b).size ≤ max a.size b.size+1 := by
  have h := Random.bits_add_le (a:ℤ) (b:ℤ) (le_max_left (bits (a:ℤ)) (bits (b:ℤ))) (le_max_right ..)
  rw [← Nat.cast_add] at h
  exact h

theorem nat_size_power (a k : ℕ) : (a^k).size ≤ k*a.size+1 := by
  induction k with
  | zero => simp [Nat.size_one]
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (Encoding.natSize_mul_le _ _).trans (by omega)

private theorem cap_for_prepared {m d} (B : Mat m d) (rk : FullColRank B) :
    LayerCap B ((d+1)*2^(2*SlideVolume.volumeWidth B)) := by
  let G := SlideVolume.volumeWidth B
  intro j
  dsimp only
  intro z
  let P := C5.block B 0 (j.val+1)
  obtain ⟨u,par,rad⟩ := C5.parity_radius P z
  refine ⟨u,par,?_⟩
  have pos : 0 < gsSq B j := C5.gs_positive B rk j
  have each (i : Fin (j.val+1)) : gsSq P i ≤ (2:ℚ)^(2*G)*gsSq B j := by
    let l : Fin d := ⟨i.val,by omega⟩
    have equal : gsSq P i = gsSq B l := by simpa only [Nat.zero_add] using C5.block_gs B rk (p:=0) (r:=j.val+1) (by omega) i
    rw [equal,← div_le_iff₀ pos]
    let q := gsSq B l / gsSq B j
    have both : Rational.Width q (2*G) := MV.width_mono (UniformVEnumIn.width_div
      (SlideVolume.operands B rk l).2.1 (SlideVolume.operands B rk j).2.1) (by dsimp [G]; omega)
    have ceil := (UniformVEnumIn.ceil_div_bits (div_nonneg (C5.gs_positive B rk l).le pos.le) both).2.2
    exact (Nat.le_ceil q).trans (by exact_mod_cast (Nat.size_le.mp ceil).le)
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  have raw : normSq (position P u) ≤ ((j.val+1:ℕ):ℚ)*((2:ℚ)^(2*G)*gsSq B j) := by
    simpa only [C5.score,zero_add] using rad.trans sum
  apply raw.trans
  rw [← mul_assoc,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_right _ pos.le
  let H := ((d+1:ℕ):ℚ)*(2:ℚ)^(2*G)
  have hi : 1≤H := one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1≤d+1)) (one_le_pow₀ (by norm_num))
  calc
    _ ≤ H := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j.val+1≤d+1)) (by positivity)
    _ ≤ H^2 := by nlinarith

def ledgerWords (d W : ℕ) := 100000*(W+163)+2*(6*W*d+2*W+2)+4*d+14

theorem prepared_work_size {m d} (B : Mat m d) (rk : FullColRank B) :
    (svpPrepared B).work.size ≤ ledgerWords d (width B) := by
  let s := width B
  let x := 2^160+s
  let G := SlideVolume.volumeWidth B
  let H := (d+1)*2^(2*G)
  have paid := (WorkBits.prepared_at (Nat.le_add_right ..) B rk (Nat.le_add_left s _) (cap_for_prepared B rk)).1
  have fx : x.size ≤ s+162 := by
    have h := nat_size_add (2^160) s
    rw [Nat.size_pow] at h
    have := UniformVEnumIn.size_le_self s
    change (2^160+s).size ≤ s+162
    omega
  have hs : H.size ≤ d+1+(2*G+1) := by
    have h := Encoding.natSize_mul_le (d+1) (2^(2*G))
    rw [Nat.size_pow] at h
    have := UniformVEnumIn.size_le_self (d+1)
    dsimp [H]; omega
  have h4 : (4^d).size ≤ 3*d+1 := by simpa only [show (4:ℕ).size=3 from rfl,Nat.mul_comm d] using nat_size_power 4 d
  have h1 := nat_size_add H 1
  have h2 := Encoding.natSize_mul_le (4^d) (H+1)
  have h3 := Encoding.natSize_mul_le (4^d*(H+1)) (x^100000)
  have xp := nat_size_power x 100000
  apply (Nat.size_le_size paid).trans
  change (4^d*(H+1)*x^100000).size ≤ _
  change _ ≤ 100000*(s+163)+2*G+4*d+14
  have unit : (1:ℕ).size=1 := rfl
  omega

theorem prepared_peak_size {m d} (B : Mat m d) (rk : FullColRank B) :
    (svpPrepared B).peak.size ≤ ledgerWords d (width B) := by
  let x := 2^160+width B
  have scan := (C5.prepared_scan B rk (Nat.le_add_left (width B) (2^160)) (Or.inr (cap_for_prepared B rk))).1
  have peak := (C5.Scan.peak scan).trans (C5.WorkBits.scan_words (Nat.le_add_right ..))
  have wx : x.size ≤ width B+162 := by
    have h := nat_size_add (2^160) (width B)
    rw [Nat.size_pow] at h
    have := UniformVEnumIn.size_le_self (width B)
    change (2^160+width B).size ≤ width B+162
    omega
  exact ((Nat.size_le_size peak).trans (nat_size_power x 4096)).trans (by unfold ledgerWords; omega)

theorem rank_ledgers {m d} (B : Mat m d) (rk : FullColRank B) :
    (rankFacets d B).localOps.size ≤ ledgerWords d (width B) ∧ (rankFacets d B).peak.size ≤ ledgerWords d (width B) := by
  apply And.intro
  · apply (Nat.size_le_size (show (rankFacets d B).localOps ≤ (svpPrepared B).work from
      (Nat.le_add_right ..).trans (Nat.le_add_right ..))).trans (prepared_work_size B rk)
  · exact (Nat.size_le_size (le_max_left ..)).trans (prepared_peak_size B rk)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.ModelWidths
