import LinftySVP.Layered.Impl.ReduceBasis.SlideDescentBoundsV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideDualColumn

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDual
open Algorithm Structured Kit ArrayKernel C5 Preprocessing FasterSVP.GDD26

open SlideGramSize (Common residualWidth residualCommon)
open private SlideGramSize.magnitude from LinftySVP.Layered.Impl.ReduceBasis.SlideGramDenominatorsV2
open private SlideGramSize.ofLength SlideGramSize.lengthOfWidth from LinftySVP.Layered.Impl.ReduceBasis.SlideGramOperandsV2

def factorWidth {m d} (B : Mat m d) := 4*SlideVolume.volumeWidth B+3
def increase {m d} (B : Mat m d) := C5.width B+m+factorWidth B+residualWidth B+2

def columnMatrix {m} (v : Point m) : Mat m 1 := fun r _ => v r

private theorem prefixCommonStep {m d} (B : Mat m d) (full : FullColRank B) (i j : Fin d)
    {b : ℕ} (current : Common (columnMatrix (dualPrefix B i j.val)) b) :
    Common (columnMatrix (dualPrefix B i (j.val+1))) (b+increase B) := by
  let v := dualPrefix B i j.val
  let g := rationalGS B j
  let x := v ⬝ᵥ col B j
  let delta : ℚ := if i=j then 1 else 0
  let q := (gsSq B j)⁻¹
  let β := ((x-delta)*q)
  let s := C5.width B
  let t := residualWidth B
  let f := factorWidth B
  obtain ⟨D,dpos,dw,denV,magV⟩ := current.bound
  obtain ⟨E,epos,ew,denB,magB⟩ := (Common.input B).bound
  have gc : Common (columnMatrix g) t := by
    have p := residualCommon B full j j.val le_rfl; rw [Gram.projected_column] at p; exact p
  obtain ⟨F,fpos,fw,denG,magG⟩ := gc.bound
  have qLen : (encRat q).length ≤ f := by rw [show q=(gsSq B j)⁻¹ from rfl,encRat_inv_length]; exact SlideGramSize.lengthOfWidth _ (SlideVolume.operands B full j).2.1
  have qw : q.den.size ≤ f := by rw [Encoding.encRat_length] at qLen; omega
  have qm := SlideGramSize.magnitude q qLen
  have xx : x.den∣D*E := sum_den_dvd _ _ _ (fun r _ =>
    (Rat.mul_den_dvd ..).trans (Nat.mul_dvd_mul (denV r 0) (denB r j)))
  have deltaD : delta.den=1 := by dsimp [delta]; split <;> decide
  have subD : (x-delta).den∣D*E := (Rat.sub_den_dvd_lcm ..).trans (Nat.lcm_dvd xx (deltaD ▸ one_dvd _))
  have denβ : β.den∣D*E*q.den := (Rat.mul_den_dvd ..).trans (Nat.mul_dvd_mul subD dvd_rfl)
  let N := D*E*q.den*F
  have dividesD : D∣N := by dsimp only [N]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _
  have bitsN : N.size ≤ b+increase B := by
    have a := Encoding.natSize_mul_le D E
    have c := Encoding.natSize_mul_le (D*E) q.den
    have e := Encoding.natSize_mul_le (D*E*q.den) F
    dsimp only [N,increase,s,t,f] at *; omega
  have xM : |(x:ℝ)| ≤ (2:ℝ)^(b+s+m) := by
    let bb : Mat m 1 := B.submatrix id (fun _ => j)
    have cols : Common bb s := (Common.input B).select id (fun _ : Fin 1 => j)
    obtain ⟨_,_,_,_,mag⟩ := (current.transpose.mul cols).bound
    exact mag 0 0
  have deltaM : |(delta:ℝ)| ≤ 1 := by dsimp [delta]; split <;> norm_num
  have subM : |((x-delta:ℚ):ℝ)| ≤ (2:ℝ)^(b+s+m+1) := by
    rw [Rat.cast_sub,pow_succ]
    exact (abs_sub _ _).trans (by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := b+s+m)])
  have mβ : |(β:ℝ)| ≤ (2:ℝ)^(b+s+m+1+f) := by
    dsimp only [β]; rw [Rat.cast_mul,abs_mul,pow_add]
    exact mul_le_mul subM qm (abs_nonneg _) (by positivity)
  have value (r : Fin m) : dualPrefix B i (j.val+1) r=v r-β*g r := by
    rw [prefix_step]; simp only [v,β,x,delta,q,g,div_eq_mul_inv]
  refine ⟨N,by dsimp [N]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos dpos epos) q.den_pos) fpos,bitsN,?_,?_⟩
  · intro r _
    change (dualPrefix B i (j.val+1) r).den∣N
    rw [value]; exact (Rat.sub_den_dvd_lcm ..).trans (Nat.lcm_dvd ((denV r 0).trans dividesD)
      ((Rat.mul_den_dvd ..).trans (Nat.mul_dvd_mul denβ (denG r 0))))
  · intro r _
    change |((dualPrefix B i (j.val+1) r:ℚ):ℝ)| ≤ _
    rw [value,Rat.cast_sub,Rat.cast_mul]
    have product := mul_le_mul mβ (magG r 0) (abs_nonneg _) (by positivity)
    rw [←pow_add] at product
    have vm := (magV r 0).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : b ≤ b+s+m+1+f+t))
    have e : b+increase B=b+s+m+1+f+t+1 := by dsimp [increase,s,t,f]; omega
    rw [e,pow_succ]
    exact (abs_sub _ _).trans (by rw [abs_mul]; change |(v r:ℝ)| ≤ _ at vm; change _*|(g r:ℝ)| ≤ _ at product; linarith)

theorem prefixCommon {m d} (B : Mat m d) (full : FullColRank B) (i : Fin d) (k : ℕ) (le : k ≤ d) :
    Common (columnMatrix (dualPrefix B i k)) (1+k*increase B) := by
  induction k with
  | zero =>
    rw [prefix_zero]; refine ⟨1,by decide,by simp [Nat.size_one],?_,?_⟩
    all_goals intro r t; simp [columnMatrix]
  | succ k ih =>
    let j : Fin d := ⟨k,le⟩
    simpa only [Nat.succ_mul,Nat.add_assoc] using prefixCommonStep B full i j (ih (by omega))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDual
