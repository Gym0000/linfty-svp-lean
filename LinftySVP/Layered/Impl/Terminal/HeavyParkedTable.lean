import LinftySVP.Layered.Impl.Terminal.HeavyTableFrame

namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy
open Algorithm Structured Kit Search PrefixRuntimeScheduler
open private Machine.nextLayer from LinftySVP.Layered.Impl.Terminal.Buckets
open private frameKeep from LinftySVP.Layered.Impl.Terminal.Table

theorem histogram_parked {a : Arena} {w : Window} {m : Memory}
    (rs : List (PrefixRecord (Fin a.totalRight) 2 a.depth)) (nd : (rs.map PrefixRecord.id).Nodup)
    (g : Geometry a w) (fit : a.Fits w) (room : BucketRoom a)
    (stage : Pass.Stage m a.counts a.links a.pitch 1) (depth : m 161=a.depth)
    (counts : ∀ i < a.pitch, m (a.counts+i)=(histogramAt rs i : ℤ))
    (starts : StableBuckets a m (histogram rs) 0)
    (leaf : ∀ i < a.pitch, m (a.linkAt 0 i)=(a.ids : ℤ)+m (a.offsets+i)) :
    ∃ z k, Steps w (Machine.counted 161 Machine.nextLayer) m z k ∧ k ≤ (31*a.pitch+17)*a.depth+3 ∧
      SameOutside (layerWrites a) m z ∧ ∀ v, TableSame a z v → ∀ u : ClassVector 2 a.depth,
        let tree := buildPackedRecordQueryTree rs
        Stored w v tree u (a.linkAt a.depth u.code.val) ∧ v (a.countAt a.depth u.code.val)=((tree.query u).length : ℤ) := by
  have top : a.totalRight ≤ w.hi := by have := fit.2.2.2; omega
  have bounded (k : ℕ) (hk : k ≤ a.depth) (i : ℕ) (hi : i < a.pitch) := (layer_bound rs nd hk hi).trans top
  obtain ⟨z,k,path,fee,f,built⟩ := layers_path (histogramAt rs) g bounded stage depth counts
  have afterC := room.afterCounts; have afterO := room.afterOffsets; have afterI := room.beforeLinks
  have pos : 0 < a.pitch := Nat.two_pow_pos _
  have keep (i : ℕ) (lo : countBase a (a.depth+1) ≤ i) (hi : i < a.links+3*a.pitch) : z i=m i :=
    frameKeep g f lo (by simpa [linkBase] using hi)
  have offsets (i : ℕ) (hi : i < a.pitch) := keep (a.offsets+i) (by omega) (by omega)
  have leaves (i : ℕ) (hi : i < a.pitch) : z (a.linkAt 0 i)=(a.ids : ℤ)+z (a.offsets+i) := by
    have eqn : z (a.linkAt 0 i)=m (a.linkAt 0 i) := by
      apply keep <;> simp only [Arena.linkAt,Nat.zero_mul,Nat.zero_add] <;> omega
    rw [eqn,offsets i hi,leaf i hi]
  have buckets : StableBuckets a z (histogram rs) 0 := by
    intro c
    obtain ⟨idx,base,len,read⟩ := starts c
    have word := offsets c.code.val c.code.isLt
    refine ⟨idx,by simpa only [Nat.zero_add] using word.trans (by simpa only [Nat.zero_add] using base),len,fun j => ?_⟩
    have hj := j.isLt
    exact (keep _ (by omega) (by omega)).trans (read j)
  exact ⟨z,k,path,fee,f,fun _ next => table_queries rs nd room fit built leaves buckets next⟩

end LinftySVP.Layered.Main.Impl.Terminal.Heavy
