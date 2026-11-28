import LinftySVP.Layered.Impl.ReduceBasis.Kern4Tidy
import LinftySVP.Layered.Impl.ReduceBasis.KernDual

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
open Algorithm Structured Kit ArrayKernel C5 Kern Preprocessing FasterSVP.GDD26
open SlideDual (columnMatrix dualPrefix prefix_step prefix_zero factorWidth)
open SlideGramSize (Common)
open private Kern4.sizeLimit from LinftySVP.Layered.Impl.ReduceBasis.Kern4Size
open private SlideGramSize.magnitude from LinftySVP.Layered.Impl.ReduceBasis.SlideGramDenominatorsV2
open private SlideGramSize.lengthOfWidth SlideGramSize.ofLength from LinftySVP.Layered.Impl.ReduceBasis.SlideGramOperandsV2

private theorem dualPrefixStep {m d} (B : Mat m d) (full : FullColRank B) (i j : Fin d)
    {b : ℕ} (current : Common (columnMatrix (dualPrefix B i j.val)) b) :
    Common (columnMatrix (dualPrefix B i (j.val+1))) (b+sizeIncrease B) := by
  let v := dualPrefix B i j.val
  let g := rationalGS B j
  let x := v ⬝ᵥ col B j
  let delta : ℚ := if i=j then 1 else 0
  let q := (gsSq B j)⁻¹
  let β := ((x-delta)*q)
  let s := C5.width B
  let t := ShortPage.gramResidual B
  let f := factorWidth B
  obtain ⟨D,dpos,dw,denV,magV⟩ := current.bound
  obtain ⟨E,epos,ew,denB,magB⟩ := (Common.input B).bound
  have gc : Common (columnMatrix g) t := by
    have p := ShortPage.residual_common B full j j.val le_rfl; rw [Gram.projected_column] at p; exact p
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
  have bitsN : N.size ≤ b+sizeIncrease B := by
    have a := Encoding.natSize_mul_le D E
    have c := Encoding.natSize_mul_le (D*E) q.den
    have e := Encoding.natSize_mul_le (D*E*q.den) F
    dsimp only [N,sizeIncrease,s,t,f,factorWidth] at *; omega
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
    have e : b+sizeIncrease B=b+s+m+1+f+t+1 := by dsimp [sizeIncrease,s,t,f,factorWidth]; omega
    rw [e,pow_succ]
    exact (abs_sub _ _).trans (by rw [abs_mul]; change |(v r:ℝ)| ≤ _ at vm; change _*|(g r:ℝ)| ≤ _ at product; linarith)

private theorem dualPrefixCommon {m d} (B : Mat m d) (full : FullColRank B) (i : Fin d) (k : ℕ) (le : k ≤ d) :
    Common (columnMatrix (dualPrefix B i k)) (1+k*sizeIncrease B) := by
  induction k with
  | zero =>
    rw [prefix_zero]; refine ⟨1,by decide,by simp [Nat.size_one],?_,?_⟩
    all_goals intro r t; simp [columnMatrix]
  | succ k ih =>
    let j : Fin d := ⟨k,le⟩
    simpa only [Nat.succ_mul,Nat.add_assoc] using dualPrefixStep B full i j (ih (by omega))

private theorem dualOperands {m d} (B : Mat m d) (full : FullColRank B) (i j : Fin d) :
    SlideDual.Operands B i j (sizeData B) := by
  let s := C5.width B
  let t := ShortPage.gramResidual B
  let W := sizeData B
  let f := factorWidth B
  let inc := sizeIncrease B
  let b := 1+j.val*inc
  let v := dualPrefix B i j.val
  let x := v ⬝ᵥ col B j
  let delta : ℚ := if i=j then 1 else 0
  have row := dualPrefixCommon B full i j.val j.isLt.le
  have dots := row.transpose.mul ((Common.input B).select id (fun _:Fin 1 => j))
  have dlen : (encRat x).length ≤ 6*(b+s+m)+3 := dots.entry 0 0
  have z : Common (fun (_ _ : Fin 1) => delta) 1 := by
    refine ⟨1,by decide,by decide,?_,?_⟩
    all_goals intro _ _; dsimp [delta]; split <;> norm_num
  have diff : (encRat (x-delta)).length ≤ 6*((b+s+m)+1+1)+3 := (dots.sub z).entry 0 0
  have yLen : (encRat (gsSq B j)⁻¹).length ≤ f := by rw [encRat_inv_length]; exact SlideGramSize.lengthOfWidth _ (SlideVolume.operands B full j).2.1
  have qlen : (encRat ((x-delta)/gsSq B j)).length ≤ (6*((b+s+m)+1+1)+3)+f := by
    rw [div_eq_mul_inv]; exact (Encoding.encRat_mul_length_le ..).trans (Nat.add_le_add diff yLen)
  have gs : Common (columnMatrix (rationalGS B j)) t := by
    have h := ShortPage.residual_common B full j j.val le_rfl; rw [Gram.projected_column] at h; exact h
  have large : b+inc ≤ Kern4.sizeLimit B+inc := by
    have mul := Nat.mul_le_mul_right inc (show j.val ≤ d+1 by omega)
    have sp : 1 ≤ s := by dsimp [s,C5.width]; omega
    change 1+j.val*inc+inc ≤ s+(d+1)*inc+inc
    omega
  have incVal : s+m+f+t+2=inc := by dsimp only [inc,sizeIncrease,s,f,factorWidth,t]; omega
  have money : (6*((b+s+m)+1+1)+3)+f+(6*t+3) ≤ W ∧ 6*(b+inc)+3 ≤ W := by
    dsimp only [W,sizeData]; omega
  refine ⟨fun r => SlideGramSize.ofLength _ ((row.entry r 0).trans (by change 6*b+3 ≤ W; omega)),
    SlideGramSize.ofLength _ (dlen.trans (by omega)),SlideGramSize.ofLength _ (diff.trans (by omega)),
    SlideGramSize.ofLength _ (qlen.trans (by omega)),?_,?_⟩
  · intro r; apply SlideGramSize.ofLength
    exact (Encoding.encRat_mul_length_le _ _).trans ((Nat.add_le_add qlen (gs.entry r 0)).trans money.1)
  · intro r
    have h := (dualPrefixCommon B full i (j.val+1) j.isLt).entry r 0
    rw [show 1+(j.val+1)*sizeIncrease B=b+inc by dsimp only [b,inc]; ring] at h
    exact SlideGramSize.ofLength _ (h.trans money.2)

/-- All triangular corrections, the Gram table and the final dual copy fit
the same cubic dimension bound as a size pass. -/
theorem dualWidths₂ {m d X} (B : Mat m d) (rank : FullColRank B) (wide : passWords m d (width B) ≤ X) :
    KernDual.DualWidths B (sizeData B) X := by
  have wd := (passRoom (by unfold sizeData; omega) (sizeData_linear B) wide).1
  refine ⟨wd,(sizeOperands_linearData B rank 0).gram,dualOperands B rank,?_⟩
  intro r i
  have hi := i.isLt
  let last : Fin d := ⟨d-1,by omega⟩
  have val := (dualOperands B rank i last).next r
  rw [show last.val+1=d by dsimp [last]; omega,SlideDual.prefix_full] at val
  exact width_mono val wd.le

end LinftySVP.Layered.Main.Impl.ReduceBasis.Kern4
