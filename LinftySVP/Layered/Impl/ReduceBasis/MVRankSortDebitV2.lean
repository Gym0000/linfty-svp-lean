import LinftySVP.Layered.Impl.ReduceBasis.MVRankCopiesDebitV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
open Algorithm Structured Kit C5 MV ArrayKernel FasterSVP.GDD26
open private meterCount from LinftySVP.Layered.Impl.ReduceBasis.MVSortMeterPaidV2

private theorem metered_count {p q d bits ops pk : ℕ} (xs : List Sort.Key) (lay : Sort.Layout p q xs.length) (u : Memory)
    (src : u Sort.src.val=(p : ℤ)) (dst : u Sort.dst.val=(q : ℤ)) (n : u Sort.n.val=(xs.length : ℤ))
    (lit : Literals u) (input : Sort.Buffer u p xs) (dim : u rank.val=(d : ℤ))
    (sig : u Filter.bitsMax.val=(bits : ℤ)) (cash : Ledger u ops pk) :
    Executed.count (.seq Filter.sortCharge Sort.code) u ≤ 26+(18+63*xs.length)*xs.length.size := by
  obtain ⟨v,head,fr,_⟩ := Filter.sort_fee_path xs.length d bits ops pk u n dim sig lit cash
  have f := fr.mono (by decide : Filter.sortFeeRegs⊆locals 217)
  have left := (fr Sort.src.val (by decide)).trans src
  have right := (fr Sort.dst.val (by decide)).trans dst
  have num := (fr Sort.n.val (by decide)).trans n
  have buf := input.keep fr (by
    intro i hit; have low := (Finset.mem_Ico.mp hit).1
    exact fun h => by have := (Finset.mem_Ico.mp ((by decide : Filter.sortFeeRegs⊆Face.bankArea) h)).2
                      have := lay.sourceHigh; omega)
  obtain ⟨_,go,_,_⟩ := Sort.code_path xs lay v left right num (local_literals f lit) buf
  have body := Sort.code_count xs lay v left right num (local_literals f lit) buf
  have meter := meterCount xs.length u n lit
  rw [Executed.seq head go]
  rw [Nat.add_mul] at body ⊢; omega

private theorem allowance (rank keys bits count : ℕ) (table : 2^rank ≤ keys) (num : count≤keys) :
    2*(initialScans rank+(26+(18+63*keys)*keys.size)+(5+(13+11*rank)*count)+(40+5*rank)) ≤
      Filter.sortingFee keys bits rank := by
  have large : 512*(rank+1)≤arithmeticFee (bits+rank) := by
    have pow := Nat.pow_le_pow_left (show 2≤bits+rank+2 by omega) 7
    change _≤64*(bits+rank+2)^8
    rw [pow_succ]
    norm_num at pow
    calc _ ≤ 64*(128*(bits+rank+2)) := by omega
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ pow)
  have grow : 2*(initialScans rank+(26+(18+63*keys)*keys.size)+(5+(13+11*rank)*count)+(40+5*rank)) ≤
      2*((10+23*keys)+(26+(18+63*keys)*keys.size)+(5+(13+11*rank)*keys)+(40+5*rank)) := by
    unfold initialScans; gcongr
  apply grow.trans
  apply le_trans _ (Nat.mul_le_mul_left ((keys+1)*(keys.size+1)) large)
  ring_nf; omega

/-- One signed-key sorting debit funds the initial table scans, this very
metered sort, the copy of the accepted facets and the rank control reserve.
At least half this debit is still available to the remaining filter stages. -/
theorem rank_sort_copy_paid {m r p q src dst ops pk : ℕ} (B : Mat m (r+1)) (rk : FullColRank B)
    (xs : List Sort.Key) (lay : Sort.Layout p q xs.length) (v a : Memory)
    (left : v Sort.src.val=(p : ℤ)) (right : v Sort.dst.val=(q : ℤ)) (len : v Sort.n.val=(xs.length : ℤ))
    (lit : Literals v) (inSort : Sort.Buffer v p xs) (dim : v rank.val=((r+1 : ℕ) : ℤ))
    (cash : Ledger v ops pk) :
    let L := (representatives B (rankFacets r (initCols B)).out).out
    let K := Filter.keyedList B L
    let F := (filterFacets B L).out
    xs.length=K.length → v Filter.bitsMax.val=(Filter.maxBits K : ℤ) →
    257<src → 257<dst → dst+F.length*(r+1) ≤ src → Packed a src F → a Enum.output.val=(src : ℤ) →
    a facets.val=(dst : ℤ) → a rank.val=((r+1 : ℕ) : ℤ) → a count.val=(F.length : ℤ) → Literals a →
    2*(initialScans (r+1)+Executed.count (.seq Filter.sortCharge Sort.code) v+Executed.count Rank.copyBody a+
        (40+5*(r+1))) ≤ Filter.sortingFee K.length (Filter.maxBits K) (r+1) := by
  intro L K F length bits hs hd apart stored fromR toR d n literals
  have correct := rankFacets_correct (initCols B) (init_fullRank rk)
  have covered : Representatives B 0 L := layers_cover rk _ (fun _ => enumerate_correct (init_fullRank rk) correct _)
  have card := representatives_length covered
  have keys : K.length=2*L.length := by simp [K,Filter.keyedList]
  have list : F.length≤K.length := keys ▸ Filter.filter_size B L
  have accounts := allowance (r+1) K.length (Filter.maxBits K) F.length (by omega) list
  have sort := metered_count xs lay v left right len lit inSort dim bits cash
  rw [length] at sort
  have copy := Rank.copy_count F a hs hd apart stored fromR toR d n literals
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideOracleV2
