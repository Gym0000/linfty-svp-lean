import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedEnumModelWidths
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLedgerWidths
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumLinearWords
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerMergedCreditV2

/-! The word allowance of a reachable VEnum child in terms of the original
rank, ambient dimension, matrix encoding and the bit lengths of its ledgers. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.ModelWidths
open Algorithm Kit C5 MV Preprocessing FasterSVP.GDD26
open private C5.init_width C5.facet_norm C5.vectorWidth from LinftySVP.Layered.Proofs.C5.Cost

def enumWordCap (m d s o p : ℕ) :=
  let C := 1+d*(digitBound m d s (3*s+1)+2)
  let E := enumData m d s
  UniformVEnumIn.arithmeticWords₂ m d (2*s+C+E)+o+p+3*d+s+9*E+60

theorem enumWords_of_facets {m d s} (B : Mat m d) (rk : FullColRank B) (V : List (Coeff d)) (facets : Facets B V)
    (t : Point m) (wb : width B ≤ s) (wt : pwidth t ≤ s) (ops pk : ℕ) :
    UniformVEnumIn.enumWords₂ B t V ops pk ≤ enumWordCap m d s ops.size pk.size := by
  let C := 1+d*(digitBound m d s (3*s+1)+2)
  let E := enumData m d s
  let en := C5.enumerate B V t
  have bound := enum_model_bounds B rk V facets t wb wt
  have pe : en.peak≤E := bound.1
  have work : en.localOps ≤ 4^d*(80*(s+1))*arithmeticFee E :=
    (Nat.le_add_right en.localOps _).trans bound.2.1
  have coef (z : Coeff d) (hz : z∈V) : zwidth z≤C := coeff_of_norm B rk wb z
    ((C5.facet_norm B wb z ((facets.2 z).mp hz)).trans (pow_le_pow_right₀ (by norm_num) (by omega)))
  have coeffList (xs : List (Coeff d)) (hs : ∀ z∈xs, zwidth z≤C) : UniformVEnumIn.coeffWords xs ≤ C := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons v vs ih => exact max_le (hs v List.mem_cons_self) (ih fun z h => hs z (List.mem_cons_of_mem _ h))
  have cw := coeffList V coef
  have base : UniformVEnumIn.enumBase B t V ≤ 2*s+C+E := by
    change width B+pwidth t+UniformVEnumIn.coeffWords V+en.peak ≤ _
    omega
  have ar := UniformVEnumIn.arithmeticWords₂_mono (m:=m) (d:=d) base
  have dw := nat_size_power 4 d
  rw [show (4:ℕ).size=3 from rfl] at dw
  have l := Encoding.natSize_mul_le (4^d) (80*(s+1))
  have r := Encoding.natSize_mul_le 80 (s+1)
  have f := Encoding.natSize_mul_le 64 ((E+2)^8)
  have pow := nat_size_power (E+2) 8
  have j := Encoding.natSize_mul_le (4^d*(80*(s+1))) (arithmeticFee E)
  have wk := Nat.size_le_size work
  have o := nat_size_add ops en.localOps
  have a := UniformVEnumIn.size_le_self (s+1)
  have b := UniformVEnumIn.size_le_self (E+2)
  have g : (max pk en.peak).size ≤ pk.size + E := by
    have sm := (UniformVEnumIn.size_le_self en.peak).trans pe
    rcases le_total pk en.peak with h|h <;> simp only [max_eq_right h, max_eq_left h] <;> omega
  change UniformVEnumIn.arithmeticWords₂ m d (UniformVEnumIn.enumBase B t V)+(ops+en.localOps).size+(max pk en.peak).size ≤
    UniformVEnumIn.arithmeticWords₂ m d (2*s+C+E)+ops.size+pk.size+3*d+s+9*E+60
  change (arithmeticFee E).size ≤ (64:ℕ).size+((E+2)^8).size at f
  rw [show (64:ℕ).size=7 from rfl] at f
  rw [show (80:ℕ).size=7 from rfl] at r
  omega

def layerInputCap (x W : ℕ) :=
  let G := 6*W*x+2*W+2
  let I := 3*(1+x*(G+1))+2
  W+1+x*(4*(2*I+G+W+1)+1)

theorem enum_cap_arithmetic {m d x W o p : ℕ} (hm : m≤x) (hd : d≤x) (hx : 4≤x) (hw : 1≤W)
    (ho : o≤ledgerWords x W) (hp : p≤ledgerWords x W) :
    enumWordCap m d (layerInputCap x W) o p ≤ x^30*W := by
  calc
    _ ≤ enumWordCap x x (layerInputCap x W) (ledgerWords x W) (ledgerWords x W) := by
      dsimp only [enumWordCap, UniformVEnumIn.arithmeticWords₂, enumData, walkData, walkResidual, C5.vectorWidth,
        digitBound, SlideGramSize.inverseWidth, MV.scoreWidth, MV.residualWidth, MV.rowWidth]
      gcongr
    _ ≤ _ := by
      obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hw
      unfold enumWordCap UniformVEnumIn.arithmeticWords₂ enumData walkData walkResidual C5.vectorWidth
        digitBound SlideGramSize.inverseWidth MV.scoreWidth MV.residualWidth MV.rowWidth layerInputCap ledgerWords
      ring_nf
      omega

theorem reachable_enum_words {m r x W} (B : Mat m (r+1)) (rk : FullColRank B) (V : List (Coeff r))
    (facets : Facets (initCols B) V) (i : ℕ) (hi : i≤layerFuel B) (ops pk : ℕ)
    (hx : 4≤x) (hm : m≤x) (hr : r+1≤x) (wb : width B≤W)
    (ob : ops.size≤ledgerWords x W) (pb : pk.size≤ledgerWords x W) :
    UniformVEnumIn.enumWords₂ (initCols B) (Layer.targetValue B i) V ops pk ≤ x^30*W := by
  have s : W≤layerInputCap x W := by dsimp only [layerInputCap]; omega
  have target := Layer.target_pwidth B rk i hi
  have wt : pwidth (Layer.targetValue B i) ≤ layerInputCap x W := by
    apply target.trans
    dsimp only [Layer.controlWidth,Layer.indexWidth,Height.sumLimit,SlideVolume.volumeWidth,layerInputCap]
    gcongr <;> omega
  exact (enumWords_of_facets _ (C5.init_fullRank rk) V facets _ ((C5.init_width B).trans (wb.trans s)) wt ops pk).trans
    (enum_cap_arithmetic hm (by omega) hx ((UniformVEnumIn.one_le_width B).trans wb) ob pb)

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.ModelWidths
