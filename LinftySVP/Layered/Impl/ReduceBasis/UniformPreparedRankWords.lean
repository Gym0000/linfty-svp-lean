import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLinearProvider
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedLayerReserve
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterScanWidths

/-! The word law for the same prepared resources as preparedEndpoint₂. Each
prefix rank retains the original row pitch and starts with the preceding
rank's two ledgers. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV Preprocessing FasterSVP.GDD26
open ModelWidths
open UniformVEnumIn (TableW)
open private C5.values_size from LinftySVP.Layered.Proofs.C5.Cost

private theorem listWords_le {d S} {vs : List (Coeff d)} (small : ∀ z∈vs,zwidth z ≤ S) :
    UniformVEnumIn.coeffWords vs ≤ S := by
  induction vs with
  | nil => exact Nat.zero_le _
  | cons z vs ih => exact max_le (small _ List.mem_cons_self) (ih fun y h => small _ (List.mem_cons_of_mem _ h))

private theorem facet_reserve {m d x W} (C : Mat m d) (rk : FullColRank C) (z : Coeff d) (rel : Relevant C z)
    (hx : 4 ≤ x) (hw : 1 ≤ W) (hm : m ≤ x) (hd : d ≤ x) (wc : width C ≤ W) : zwidth z ≤ dataReserve x W := by
  apply (facet_words C rk z rel).trans
  calc
    _ ≤ 1+x*(digitBound x x W (3*W)+2) := by dsimp only [digitBound,SlideGramSize.inverseWidth]; gcongr
    _ ≤ _ := by
      obtain ⟨u,ex⟩ := Nat.exists_eq_add_of_le hx
      obtain ⟨v,ew⟩ := Nat.exists_eq_add_of_le hw
      rw [ex,ew]; dsimp only [digitBound,SlideGramSize.inverseWidth,dataReserve]
      ring_nf; omega

theorem rankWords_reserve {m d x W} (B : Mat m d) (rank : FullColRank B) (i : Fin d) (hx : 4 ≤ x) (hw : 1 ≤ W)
    (hm : m ≤ x) (hd : d ≤ x) (wb : width B ≤ W) :
    layerBounds₂.ofLayers.ofRepresentatives.words B i ≤ wordReserve x W := by
  let r := i.val
  let C := Rank.subbasis B (r+1) i.isLt
  let P := Rank.prefixResult B r i.isLt.le
  let R := representatives C P.out
  let F := filterFacets C R.out
  let A := Layer.built C P.out
  let n := 2^(r+1)
  let S := dataReserve x W
  let X := wordReserve x W
  let H := ledgerWords x W
  have more : r+1 ≤ x := i.isLt.trans_le hd
  have rk : FullColRank C := Rank.subbasis_fullRank rank _ i.isLt
  have wc : width C ≤ W := (subbasis_width B (r+1) i.isLt).trans wb
  have facets : Facets (initCols C) P.out := rankFacets_correct _ (C5.init_fullRank rk)
  obtain ⟨head,ledger,_,_⟩ := scale_basics hx hw
  obtain ⟨allow,straight,_⟩ := scale_words hx hw hm more
  have data : S ≤ X := (by omega : S ≤ 32*(S+8)).trans straight
  have dom : W ≤ S ∧ 1+2*m ≤ S ∧ r+1 ≤ S := by dsimp only [S]; omega
  have ns : n.size ≤ S := by change (2^(r+1)).size ≤ _; rw [Nat.size_pow]; dsimp only [S]; omega
  have fsz := (control_words C rk (layerFuel C) le_rfl hx hw hm more wc).2.2.2
  have gh : ledgerWords (r+1) (width C) ≤ H := by dsimp only [H,ledgerWords]; gcongr
  have both := rank_ledgers C rk
  have ops : (P.localOps+(R.localOps+F.localOps)).size ≤ H := both.1.trans gh
  have pk : (max P.peak (max R.peak F.peak)).size ≤ H := both.2.trans gh
  have oldO : P.localOps.size ≤ S := (Nat.size_le_size (Nat.le_add_right ..)).trans (ops.trans ledger)
  have oldP : P.peak.size ≤ S := (Nat.size_le_size (le_max_left ..)).trans (pk.trans ledger)
  have b := Layer.reps_model C P.out
  change R=⟨tableValues A.out,4*n+arithmeticFee (width C)+A.localOps,[],max (width C) A.peak⟩ at b
  let st := Layers.initial C n P.localOps P.peak
  have startO : (st.ops+A.localOps).size ≤ H := by
    apply (Nat.size_le_size (show st.ops+A.localOps ≤ P.localOps+(R.localOps+F.localOps) by
      rw [b]; change P.localOps+4*n+arithmeticFee (width C)+A.localOps ≤ P.localOps+(4*n+arithmeticFee (width C)+A.localOps+_)
      omega)).trans ops
  have startP : (max st.peak A.peak).size ≤ H := by
    apply (Nat.size_le_size (show max st.peak A.peak ≤ max P.peak (max R.peak F.peak) by
      rw [b]; change max (max P.peak (width C)) A.peak ≤ max P.peak (max (max (width C) A.peak) _)
      omega)).trans pk
  have empty : TableW st.table S := by
    intro z hz
    obtain ⟨v,h⟩ := (UniformVEnumIn.mem_tableValues_iff _ _).mp hz
    simp [st,Layers.initial] at h
  obtain ⟨loop,table,cap⟩ := repeat_reserve C rk P.out facets hx hw hm more wc _ st (by change 0+_ ≤ _; omega)
    (by simp [st,Layers.initial,n]) empty (fun _ => ⟨startO,startP⟩)
  have output : R.out=tableValues A.out := by rw [b]
  have zs (z) (hz : z∈R.out) : zwidth z ≤ S := table z (output ▸ hz)
  have length : R.out.length ≤ n := output ▸ (C5.values_size A.out).trans cap.le
  have sizeR : (2*R.out.length+1).size ≤ S := by
    have mul := Encoding.natSize_mul_le 2 n
    have plus := nat_size_add (2*n) 1
    have nbits : n.size=r+1+1 := Nat.size_pow
    apply (Nat.size_le_size (by omega : 2*R.out.length+1 ≤ 2*n+1)).trans
    have unit : (1:ℕ).size=1 := rfl
    have two : (2:ℕ).size=2 := rfl
    dsimp only [S]; omega
  have bill := (repsBill_le (S:=S) n (width C) (layerFuel C) P.localOps P.peak (by dsimp only [S]; omega) ns
    ((UniformVEnumIn.size_le_self _).trans (wc.trans dom.1)) fsz oldO oldP).trans straight
  have height := height_reserve C rk hx hw hm more wc
  have basis := basisMeterWords_le C
  have input : prepareWords C ≤ X := by
    change max (basisMeterWords C) (max (heightWords C) (width C).size) ≤ _
    have abs := UniformVEnumIn.size_le_self (width C)
    dsimp only [S,X] at *; omega
  have filtO : (P.localOps+R.localOps+F.localOps).size ≤ S := by simpa only [Nat.add_assoc] using ops.trans ledger
  have filtP : (max (max P.peak R.peak) F.peak).size ≤ S := by simpa only [max_assoc] using pk.trans ledger
  have filt := (filterWords_le C R.out _ _ (wc.trans dom.1) dom.2.1 dom.2.2 zs sizeR filtO filtP).trans allow
  have fdata (z) (hz : z∈F.out) : zwidth z ≤ S :=
    facet_reserve C rk z ((rankFacets_correct C rk).2 z |>.mp hz) hx hw hm more wc
  have copy : rankCopyWords F.out ≤ X := by
    have capF : F.out.length ≤ 2*R.out.length := Filter.filter_size C R.out
    have lenF := (Nat.size_le_size (by omega : F.out.length ≤ 2*R.out.length+1)).trans sizeR
    have wid := listWords_le fdata
    change max (max 1 F.out.length.size) (UniformVEnumIn.coeffWords F.out) ≤ X
    omega
  exact max_le (max_le input (max_le bill (max_le loop ((listWords_le table).trans data)))) (max_le filt copy)

/-- The closed word bound used by both the original basic call and all the
nested reserve children. -/
theorem preparedWords₂_le {m d} (B : Mat m d) (ad : SlideOracleV2.Admissible B) :
    preparedWords₂ B ≤ (m+d+2)^41*width B := by
  let x := m+d+2
  have hx : 4 ≤ x := by have := ad.columns_le_rows; have := ad.positive; dsimp [x]; omega
  have hm : m ≤ x := by dsimp [x]; omega
  have hd : d ≤ x := by dsimp [x]; omega
  have hw := UniformVEnumIn.one_le_width B
  have rank : layerBounds₂.ofLayers.ofRepresentatives.maxWords B ≤ wordReserve x (width B) :=
    Finset.sup_le fun i _ => rankWords_reserve B ad.independent i hx hw hm hd le_rfl
  have basic := basisMeterWords_le B
  have base := (scale_basics hx hw).1
  have span := (scale_words hx hw hm hd).2.1
  rw [preparedWords₂,ite_eq_right (Nat.ne_of_gt ad.positive)]
  change max _ (max _ _) ≤ wordReserve x (width B)
  exact max_le rank (max_le (basic.trans (by omega)) (finalPick_reserve B ad.independent hx hw hm hd le_rfl))

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
