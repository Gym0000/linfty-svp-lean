import LinftySVP.Layered.Impl.Terminal.Table

/-! A completed heavy table can be queried after a C11 or C2 return.
Only the original count-through-link interval needs to survive the call. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy
open Algorithm Structured Kit Search PrefixRuntimeScheduler
open private Cell.first_le from LinftySVP.Layered.Impl.Terminal.LayerCell
open private counts from LinftySVP.Layered.Impl.Terminal.HeavyLayout

def TableSame (a : Arena) (m v : Memory) : Prop :=
  ∀ i, a.counts ≤ i → i < linkBase a (a.depth+1) → v i=m i

theorem table_queries {a : Arena} {w : Window} {m v : Memory}
    (rs : List (PrefixRecord (Fin a.totalRight) 2 a.depth)) (distinct : (rs.map PrefixRecord.id).Nodup)
    (room : BucketRoom a) (fit : a.Fits w) (rows : Prefix a (histogramAt rs) a.depth m)
    (leaves : ∀ i < a.pitch, m (a.linkAt 0 i)=(a.ids : ℤ)+m (a.offsets+i))
    (buckets : StableBuckets a m (histogram rs) 0) (same : TableSame a m v) (u : ClassVector 2 a.depth) :
    let tree := buildPackedRecordQueryTree rs
    Stored w v tree u (a.linkAt a.depth u.code.val) ∧ v (a.countAt a.depth u.code.val)=((tree.query u).length : ℤ) := by
  have cp := room.afterCounts; have op := room.afterOffsets; have ip := room.beforeLinks
  unfold countBase at cp
  have word (k : ℕ) (bound : k ≤ a.depth) (i : ℕ) (hi : i < a.pitch) :
      v (a.countAt k i)=m (a.countAt k i) := by
    have size := Nat.mul_le_mul_right a.pitch (Nat.succ_le_succ bound)
    change (k+1)*a.pitch ≤ (a.depth+1)*a.pitch at size
    rw [Nat.add_mul,Nat.one_mul] at size
    apply same <;> simp only [Arena.countAt,linkBase] <;> omega
  have link (k : ℕ) (bound : k ≤ a.depth) (i : ℕ) (hi : i < a.pitch) (c : ℕ) (cell : c < 3) :
      v (a.linkAt k i+c)=m (a.linkAt k i+c) := by
    have size := Nat.mul_le_mul_right a.pitch (Nat.succ_le_succ bound)
    change (k+1)*a.pitch ≤ (a.depth+1)*a.pitch at size
    rw [Nat.add_mul,Nat.one_mul] at size
    apply same <;> simp only [Arena.linkAt,linkBase] <;> omega
  have node (k : ℕ) (bound : k ≤ a.depth) (i : ℕ) (hi : i < a.pitch) :
      v (a.linkAt k i)=m (a.linkAt k i) := by simpa using link k bound i hi 0 (by decide)
  have off (i : ℕ) (hi : i < a.pitch) : v (a.offsets+i)=m (a.offsets+i) := by apply same <;> (try unfold linkBase) <;> omega
  have fields : Links a v := by
    refine ⟨fun i hi => ?_,fun k hk i hi => ?_⟩
    · rw [node 0 (Nat.zero_le _) i hi,off i hi,leaves i hi]
    · have first := (Cell.first_le (2^k) i).trans_lt hi
      simpa only [node (k+1) (by omega) i hi,link (k+1) (by omega) i hi 1 (by decide),
        link (k+1) (by omega) i hi 2 (by decide),word k hk.le _ first] using rows.links k hk i hi
  have all : StableBuckets a v (histogram rs) 0 := by
    intro c
    obtain ⟨start,base,sz,read⟩ := buckets c
    have addr := off c.code.val c.code.isLt
    refine ⟨start,by simpa only [Nat.zero_add] using addr.trans (by simpa only [Nat.zero_add] using base),sz,fun i => ?_⟩
    apply (same _ ?_ ?_).trans (read i)
    all_goals have idx := i.isLt; (try unfold linkBase); omega
  have allCounts : CountRows a v (histogram rs) 0 := fun k hk i hi => by
    refine ⟨?_,layer_bound rs distinct hk hi⟩
    simpa only [Nat.zero_add,histogramAt,counts] using (word k hk i hi).trans (rows.row k hk i hi)
  have value := (word a.depth le_rfl u.code.val u.code.isLt).trans (rows.row a.depth le_rfl u.code.val u.code.isLt)
  rw [histogramAt,full_layers_lookup (by decide : 0 < 2),FiniteTable.lookup_sumAll,← length_tableReport] at value
  exact ⟨by simpa only [Nat.zero_add,buildPackedRecordQueryTree] using
    stored_of_layers fit fields (histogram rs) u le_rfl (by simp [Arena.pitch]) (dvd_zero _) allCounts all,
    by simpa only [buildPackedRecordQueryTree,query_buildPackedQueryTree] using value⟩

end LinftySVP.Layered.Main.Impl.Terminal.Heavy
