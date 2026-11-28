import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSlotWidths
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedHeightWidths

/-! A common dimension scale for all prefixes of a prepared matrix. The
exponent of the encoded input width stays one in every estimate below. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV Preprocessing FasterSVP.GDD26
open ModelWidths
open private C5.init_width C5.vectorWidth from LinftySVP.Layered.Proofs.C5.Cost

def dataReserve (x W : ℕ) := x^22*W
def wordReserve (x W : ℕ) := x^41*W
def indexCap (x W : ℕ) := 3*(1+x*(6*W*x+2*W+2+1))+2
def targetCap (x W : ℕ) := 2*indexCap x W+(6*W*x+2*W+2)+W+1

local macro "reserve_arith" hx:ident hw:ident : tactic => `(tactic|
  (obtain ⟨u,ex⟩ := Nat.exists_eq_add_of_le $hx
   obtain ⟨v,ew⟩ := Nat.exists_eq_add_of_le $hw
   rw [ex,ew]
   repeat' apply And.intro
   all_goals ring_nf <;> omega))

theorem subbasis_width {m d} (B : Mat m d) (r : ℕ) (hr : r≤d) : width (Rank.subbasis B r hr) ≤ width B := by
  have small := size_column_block_le B (Fin.castLE hr) (fun i j h => Fin.ext (congrArg (fun t : Fin d => t.val) h)) hr
  change size (Rank.subbasis B r hr) ≤ size B at small
  unfold C5.width; omega

theorem scale_basics {x W : ℕ} (hx : 4≤x) (hw : 1≤W) :
    W+2*x+8 ≤ dataReserve x W ∧ ledgerWords x W ≤ dataReserve x W ∧
    layerInputCap x W+x+8 ≤ dataReserve x W ∧ 4*targetCap x W+8 ≤ dataReserve x W := by
  dsimp only [dataReserve,ledgerWords,layerInputCap,targetCap,indexCap]
  reserve_arith hx hw

theorem scale_words {m d x W : ℕ} (hx : 4≤x) (hw : 1≤W) (hm : m≤x) (hd : d≤x) :
    slotCap m d (dataReserve x W) ≤ wordReserve x W ∧
      32*(dataReserve x W+8)≤wordReserve x W ∧ x^30*W ≤ wordReserve x W := by
  suffices h : slotCap x x (dataReserve x W) ≤ wordReserve x W ∧
      32*(dataReserve x W+8)≤wordReserve x W ∧ x^30*W ≤ wordReserve x W by
    exact ⟨(by dsimp only [slotCap,scoreCap,UniformVEnumIn.arithmeticWords₂]; gcongr : _ ≤ slotCap x x _).trans h.1,h.2⟩
  dsimp only [dataReserve,wordReserve,slotCap,scoreCap,UniformVEnumIn.arithmeticWords₂]
  reserve_arith hx hw

theorem model_index_target {m r x W} (B : Mat m (r+1)) (rk : FullColRank B) (i : ℕ) (hi : i≤layerFuel B)
    (hm : m≤x) (hd : r+1≤x) (wb : width B≤W) :
    i.size ≤ indexCap x W ∧ Layer.controlWidth B ≤ targetCap x W ∧ pwidth (Layer.targetValue B i) ≤ layerInputCap x W := by
  have index : Layer.indexWidth B ≤ indexCap x W := by
    dsimp only [Layer.indexWidth,Height.sumLimit,SlideVolume.volumeWidth,indexCap]; gcongr
  have control : Layer.controlWidth B ≤ targetCap x W := by
    dsimp only [Layer.controlWidth,targetCap,SlideVolume.volumeWidth]; gcongr
  refine ⟨(Layer.layer_index_width B rk i hi).trans index,control,(Layer.target_pwidth B rk i hi).trans ?_⟩
  change 1+m*(4*Layer.controlWidth B+1) ≤ W+1+x*(4*targetCap x W+1)
  gcongr <;> omega

theorem joined_reserve {m r x W} (B : Mat m (r+1)) (rk : FullColRank B) (V : List (Coeff r))
    (facets : Facets (initCols B) V) (i : ℕ) (hi : i≤layerFuel B) (hx : 4≤x) (hw : 1≤W)
    (hm : m≤x) (hd : r+1≤x) (wb : width B≤W) {z} (hz : z∈(Layer.neighborResult B V i).out) :
    zwidth z+i.size+1 ≤ dataReserve x W := by
  obtain ⟨ix,_,target⟩ := model_index_target B rk i hi hm hd wb
  let s := layerInputCap x W
  have w : width (initCols B) ≤ s := (C5.init_width B).trans (wb.trans (by dsimp only [s,layerInputCap]; omega))
  have en := (enum_model_bounds _ (C5.init_fullRank rk) V facets _ w target).2.2 z hz
  have hr : r≤x := by omega
  calc
    _ ≤ 1+x*(x+1+digitBound x x s (3*s+1)+2)+indexCap x W+1 := by
      apply Nat.add_le_add_right (Nat.add_le_add (en.trans ?_) ix) 1
      dsimp only [digitBound,SlideGramSize.inverseWidth]; gcongr
    _ ≤ _ := by dsimp only [s,digitBound,SlideGramSize.inverseWidth,indexCap,layerInputCap,dataReserve]; reserve_arith hx hw

theorem height_reserve {m r x W} (B : Mat m (r+1)) (rk : FullColRank B) (hx : 4≤x) (hw : 1≤W)
    (hm : m≤x) (hd : r+1≤x) (wb : width B≤W) : heightWords B ≤ wordReserve x W := by
  let v := 6*W*x+2*W+2
  let R := 2+3*W+SlideGramSize.inverseWidth x (2*W+x)+2*x+x
  let G := (6*(W+R+x)+3)+(4*v+3)+(6*R+3)
  have vol : SlideVolume.volumeWidth B ≤ v := by dsimp only [SlideVolume.volumeWidth,v]; gcongr
  have res : ShortPage.gramResidual B ≤ R := by dsimp only [ShortPage.gramResidual,R,SlideGramSize.inverseWidth]; gcongr
  have g : ShortPage.gramData B ≤ G := by dsimp only [ShortPage.gramData,G]; gcongr
  have gw : gramWordCap m (r+1) (ShortPage.gramData B) ≤ gramWordCap x x G := by dsimp only [gramWordCap]; gcongr
  apply (heightWords_linear B rk).trans
  calc
    _ ≤ max (gramAllowance x (gramWordCap x x G))
        (max (2*Height.sumLimit x (gramWordCap x x G)+1) (fuelWordCap x v)) := by
      dsimp only [gramAllowance,Height.sumLimit,fuelWordCap]; gcongr
    _ ≤ _ := by
      dsimp only [G,R,v,gramWordCap,gramAllowance,Height.sumLimit,fuelWordCap,wordReserve,SlideGramSize.inverseWidth]
      simp only [max_le_iff]
      reserve_arith hx hw

theorem finalPick_reserve {m d x W} (B : Mat m d) (rk : FullColRank B) (hx : 4≤x) (hw : 1≤W)
    (hm : m≤x) (hd : d≤x) (wb : width B≤W) : finalPickWords B ≤ wordReserve x W := by
  apply (finalPickWords_le B rk).trans
  calc
    _ ≤ pickWordCap x x (pickData x x W) := by
      dsimp only [pickWordCap,pickData,digitBound,SlideGramSize.inverseWidth,ledgerWords,UniformVEnumIn.arithmeticWords₂]
      gcongr
    _ ≤ _ := by
      dsimp only [pickWordCap,pickData,digitBound,SlideGramSize.inverseWidth,ledgerWords,UniformVEnumIn.arithmeticWords₂,wordReserve]
      reserve_arith hx hw

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
