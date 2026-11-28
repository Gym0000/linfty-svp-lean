import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedMeterWidths
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedEnumReserve
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumInPop
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPickV3

/-! Real candidate visits in the final pick. All previously selected scores
come from the same facet list and both ledgers grow along that fold. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV Preprocessing FasterSVP.GDD26
open ModelWidths
open UniformVEnumIn (arithmeticWords₂)
open private Selection.testOps Selection.testArgs Selection.difference from LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedPickChoose

theorem priceWords_le {m d S} (z : Coeff d) (W ops pk : ℕ) (wb : W≤S) (zw : zwidth z≤S)
    (ow : ops.size≤S) (pw : pk.size≤S) :
    priceWords z W ops pk ≤ arithmeticWords₂ m d S + 32*(S+8) := by
  have cw : coeffWords z ≤ arithmeticWords₂ m d S := (UniformVEnumIn.enumArithmetic_bounds (m:=m) (d:=d) zw).2.2.2.2
  have nw : (W+zwidth z).size ≤ 2*S := (UniformVEnumIn.size_le_self _).trans (by omega)
  have bill := billBudget_width_le (W+zwidth z) ops pk (W:=2*S+7) (by omega) (by omega) (by omega) (by omega)
  unfold priceWords
  omega

private theorem choose_le {d} (old : Pick.Acc d) (q : ℚ) {K : ℕ} (kpos : 1≤K) (qw : Rational.Width q K)
    (prior : ∀ b z, old=some (b,z) → Rational.Width b K) : Selection.chooseWords old q ≤ 4*K+1 := by
  have wq := wq_le_twice qw
  rcases old with _|⟨b,z⟩
  · change max _ 0 ≤ _; omega
  · have bw := prior b z rfl
    have trace := scalar_image_width (Layered.block Selection.testOps) (Selection.testArgs q b) kpos (by
      simp only [Selection.testArgs,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      exact ⟨qw.num, qw.den, bw.num, bw.den⟩)
    change _ ≤ 2*(2*K)+1 at trace
    have f := (Random.bits_mul_le b.num (q.den:ℤ)).trans (Nat.add_le_add bw.num qw.den)
    have g := (Random.bits_mul_le q.num (b.den:ℤ)).trans (Nat.add_le_add qw.num bw.den)
    have diff := Random.bits_sub_le _ _ f g
    change max _ (max (scalarTrace _ _).2.width (bits (b.num*(q.den:ℤ)-q.num*(b.den:ℤ)))) ≤ _
    omega

private theorem score_zero_le {m d S} (B : Mat m d) (z : Coeff d) (wb : width B≤S) (zw : zwidth z≤S)
    (hm : 1+2*m≤S) : Rational.Width (C5.score B 0 z) (arithmeticWords₂ m d S) := by
  have p0 : pwidth (0:Point m)≤S := by simpa [pwidth,show (1:ℕ).size=1 from rfl,Nat.mul_comm m 2] using hm
  have num := UniformVEnumIn.enumOrigin_bound (m:=m) (d:=d) (W:=2*S) le_rfl
  have sc := (le_max_right (2*rowOperandLimit d (2*S)+1) (2*scoreOperandLimit m d (2*S)+1)).trans num
  exact MV.width_mono (UniformVEnumIn.score_width_le B 0 z (2*S) (by omega) (by omega) (by omega)) (by omega)

private theorem picked_score {m d S} (B : Mat m d) (V : List (Coeff d)) (ops pk : ℕ)
    (wb : width B≤S) (hm : 1+2*m≤S) (fac : ∀ z∈V, zwidth z≤S) :
    ∀ k≤V.length, ∀ b z, (Pick.scanned B V ops pk k).out=some (b,z) → Rational.Width b (arithmeticWords₂ m d S) := by
  intro k
  induction k with
  | zero => intro _ b z h; contradiction
  | succ k ih =>
    intro hk b z hit
    let j : Fin V.length := ⟨k,hk⟩
    rw [Pick.scanned_next B V ops pk j] at hit
    change Pick.prefer (Pick.scanned B V ops pk k).out (C5.score B 0 V[j]) V[j] = some (b,z) at hit
    have next := score_zero_le B V[j] wb (fac _ (List.getElem_mem j.isLt)) hm
    cases old : (Pick.scanned B V ops pk k).out with
    | none => simp [old,Pick.prefer] at hit; exact hit.1 ▸ next
    | some v =>
      obtain ⟨a,y⟩ := v
      simp only [old,Pick.prefer] at hit
      split at hit
      · cases hit; exact next
      · cases hit; exact ih (by omega) _ _ old

private theorem pick_mono {m d} (B : Mat m d) (V : List (Coeff d)) (ops pk : ℕ) {i k} (ik : i≤k) (kv : k≤V.length) :
    let f := Pick.scanned B V ops pk
    (f i).localOps≤(f k).localOps ∧ (f i).peak≤(f k).peak := by
  induction k with
  | zero =>
    obtain rfl : i=0 := by omega
    exact ⟨le_rfl,le_rfl⟩
  | succ k ih =>
    by_cases eq : i=k+1
    · subst i; exact ⟨le_rfl,le_rfl⟩
    have prev := ih (by omega) (by omega)
    let j : Fin V.length := ⟨k,kv⟩
    have en := Pick.scanned_next B V ops pk j
    exact ⟨prev.1.trans (en ▸ Nat.le_add_right ..),prev.2.trans (en ▸ le_max_left ..)⟩

def pickWordCap (m d S : ℕ) := 5*arithmeticWords₂ m d S+32*(S+8)+1

theorem pickWords_le {m d S} (B : Mat m d) (V : List (Coeff d)) (ops pk : ℕ)
    (wb : width B≤S) (hm : 1+2*m≤S) (fac : ∀ z∈V, zwidth z≤S) (len : V.length.size≤S)
    (ow : (ops+(Pick.folded B V).localOps).size≤S) (pw : (max pk (Pick.folded B V).peak).size≤S) :
    pickWords B V ops pk ≤ pickWordCap m d S := by
  let A := arithmeticWords₂ m d S
  have pos : 1≤A := by have := UniformVEnumIn.small_le_arithmeticWords₂ m d S; dsimp [A]; omega
  apply max_le
  · dsimp [pickWordCap]; omega
  · apply Finset.sup_le
    intro j _
    have mono := pick_mono B V ops pk j.isLt.le le_rfl
    dsimp only at mono
    rw [Pick.full] at mono
    have pw' := (Nat.size_le_size mono.2).trans pw
    have zw := fac V[j] (List.getElem_mem j.isLt)
    have pr := priceWords_le (m:=m) V[j] (width B) _ _ wb zw ((Nat.size_le_size mono.1).trans ow) pw'
    have org : originWords m d (width B+zwidth V[j])≤A := UniformVEnumIn.enumOrigin_bound (by omega)
    have ch := choose_le _ _ pos (score_zero_le B V[j] wb zw hm) (picked_score B V ops pk wb hm fac _ j.isLt.le)
    change max _ (max (priceWords _ _ _ _) (Selection.chooseWords _ _)) ≤ 5*A+32*(S+8)+1
    dsimp only [A] at *
    omega

def pickData (m d W : ℕ) := W+(1+2*m)+(1+d*(digitBound m d W (3*W)+2))+ledgerWords d W+d+4

theorem finalPickWords_le {m d} (B : Mat m d) (rk : FullColRank B) :
    finalPickWords B ≤ pickWordCap m d (pickData m d (width B)) := by
  let f := rankFacets d B
  let S := pickData m d (width B)
  have fac := C5.rankFacets_correct B rk
  have len := Nat.size_le_size (Rank.rank_size B)
  change f.out.length.size ≤ (2*2^d).size at len
  have mul := Encoding.natSize_mul_le 2 (2^d)
  rw [Nat.size_pow,show (2:ℕ).size=2 from rfl] at mul
  have full_ops : f.localOps+(Pick.folded B f.out).localOps ≤ (svpPrepared B).work := by
    apply le_trans _ (Nat.le_add_right (svpPrepared B).localOps _)
    change f.localOps+_ ≤ f.localOps+(C5.pick B f.out).localOps
    rw [Pick.model]
  have full_pk : max f.peak (Pick.folded B f.out).peak=(svpPrepared B).peak := by
    change _=max f.peak (C5.pick B f.out).peak
    rw [Pick.model]
  have op := (Nat.size_le_size full_ops).trans (prepared_work_size B rk)
  have pk := full_pk ▸ prepared_peak_size B rk
  apply pickWords_le B f.out f.localOps f.peak (S:=S)
  all_goals try (dsimp only [S,pickData]; omega)
  intro z hz
  have bound := facet_words B rk z ((fac.2 z).mp hz)
  dsimp [S,pickData]; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
