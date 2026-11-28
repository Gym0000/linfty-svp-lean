import LinftySVP.Layered.Impl.ReduceBasis.MVFilterModel
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerLoop
import LinftySVP.Layered.Impl.ReduceBasis.MVRank

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
open Algorithm Structured Kit C5 ArrayKernel

def subbasis {m d} (B : Mat m d) (r : ℕ) (within : r≤d) : Mat m r :=
  fun i j => B i ⟨j.val,j.isLt.trans_le within⟩
@[simp] theorem subbasis_full {m d} (B : Mat m d) : subbasis B d le_rfl=B := rfl
@[simp] theorem previous {m d r} (B : Mat m d) (h : r+1≤d) :
    C5.initCols (subbasis B (r+1) h)=subbasis B r ((Nat.le_succ r).trans h) := rfl

theorem layers_size {m r} (B : Mat m (r+1)) (V : List (Coeff r)) (f i : ℕ) (A : Table (r+1)) :
    (C5.layers B V f i A).out.size=A.size := by
  have insertSize (L : List (Coeff r)) (i : ℕ) (T : Table (r+1)) : (L.foldlM (C5.layerInsert B i) T).out.size=T.size := by
    induction L generalizing T with
    | nil => rfl
    | cons z zs ih =>
      rw [List.foldlM_cons]
      change (zs.foldlM (C5.layerInsert B i) (C5.layerInsert B i T z).out).out.size=T.size
      rw [ih,Layer.same_size]
  induction f generalizing i A with
  | zero => rfl
  | succ f ih =>
    cases done : (C5.layerDone B A (Layer.lowerValue B i)).out with
    | true => rw [Layer.stop_model B V A i f done]
    | false =>
      rw [Layer.go_model B V A i f done]
      change (C5.layers B V f (i+1) (Layer.inserted B V i A).out).out.size=_
      rw [ih]; exact insertSize _ _ _

theorem representatives_size {m r} (B : Mat m (r+1)) (V : List (Coeff r)) :
    (C5.representatives B V).out.length≤2^(r+1) := by
  let A : Table (r+1) := Array.replicate (2^(r+1)) none
  let T := (C5.layers B V (C5.layerFuel B) 0 A).out
  have sz : T.size=2^(r+1) := (layers_size B V _ _ A).trans (by simp [A])
  change (T.toList.filterMap (fun x => x.map Prod.fst)).length≤_
  exact (List.length_filterMap_le ..).trans (by simp [sz])

theorem rank_size {m d} (B : Mat m d) : (C5.rankFacets d B).out.length≤2*(2^d) := by
  cases d with
  | zero => change 0≤2*2^0; decide
  | succ r =>
    let v := (C5.rankFacets r (C5.initCols B)).out
    let l := (C5.representatives B v).out
    exact (Filter.filter_size B l).trans (Nat.mul_le_mul_left _ (representatives_size B v))

def savedAt (p m d : ℕ) := p+2*m*d
def workAt (p m d : ℕ) := savedAt p m d+2*2^d*d
def inWindow (p m d : ℕ) := Finset.Ico (savedAt p m d) (limit p m d)

theorem layer_top_mono {a b m r d n N : ℕ} (addr : a≤b) (dim : r≤d) (cap : n≤N) :
    Layer.top a m r n≤Layer.top b m d N := by
  unfold Layer.top Layer.scratch Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG
  apply max_le_max
  · gcongr
  · gcongr
theorem scratch_mono {a b m r d n N : ℕ} (addr : a≤b) (dim : r≤d) (cap : n≤N) :
    Layer.scratch a m r n≤Layer.scratch b m d N := by unfold Layer.scratch; gcongr
theorem work_le_limit (p m d : ℕ) : workAt p m d≤limit p m d := by
  apply le_trans _ (le_max_right _ _ : _≤limit p m d)
  dsimp [workAt,savedAt,Layer.scratch,Filter.footprint]; omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
