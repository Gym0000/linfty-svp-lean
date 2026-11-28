import LinftySVP.Layered.Impl.Terminal.Layers
import LinftySVP.Search.PrefixRuntimeEncoding

/-! From the raw stable ID buckets and histogram to every binary query.
The layer width bound is derived from distinct occurrence IDs in the group. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy
open Algorithm Structured Kit Search PrefixRuntimeScheduler Moments
open private regs_low from LinftySVP.Layered.Impl.Terminal.Layers

private theorem prefix_le {n : ℕ} (u : ClassVector 2 n) (k : ℕ) (t : FiniteTable 2 ℕ n) :
    FiniteTable.prefixCount k t u ≤ FiniteTable.dominanceSum t u := by
  induction u generalizing k with
  | nil => cases k <;> rfl
  | @cons n b u ih =>
    cases k with
    | zero => rfl
    | succ k =>
      apply (ih k t[b.val]).trans
      change _ ≤ ((t.toList.take (b.val+1)).map (fun r => FiniteTable.dominanceSum r u)).sum
      apply List.le_sum_of_mem
      apply List.mem_map.mpr
      have idx : b.val < (t.toList.take (b.val+1)).length := by simp; omega
      refine ⟨t[b.val],?_,rfl⟩
      simpa only [List.getElem_take,Vector.getElem_toList] using
        List.getElem_mem (l := t.toList.take (b.val+1)) (n := b.val) idx

def histogramAt {n N : ℕ} (rs : List (PrefixRecord (Fin N) 2 n)) :=
  tableValues (FiniteTable.map List.length (histogram rs))

theorem layer_bound {n N : ℕ} (rs : List (PrefixRecord (Fin N) 2 n)) (unique : (rs.map PrefixRecord.id).Nodup)
    {k i : ℕ} (hk : k ≤ n) (hi : i < 2^n) :
    layerValues 2 (histogramAt rs) k i ≤ N := by
  obtain ⟨u,eqn⟩ := ClassVector.code_surjective 2 n ⟨i,hi⟩
  have pos : u.code.val = i := congrArg Fin.val eqn
  rw [← pos,histogramAt,layers_lookup_suffix (by decide : 0 < 2) _ _ _ hk,FiniteTable.lookup_suffixSums]
  apply (prefix_le ..).trans
  rw [← length_tableReport,← query_buildQueryTree]
  exact (query_nodup rs u unique).length_le_card.trans_eq (Fintype.card_fin N)

structure BucketRoom (a : Arena) : Prop where
  afterCounts : countBase a (a.depth+1) ≤ a.offsets
  afterOffsets : a.offsets+a.pitch ≤ a.ids
  beforeLinks : a.ids+a.totalRight ≤ a.links

private theorem frameKeep {a : Arena} {w : Window} {m v : Memory} (g : Geometry a w)
    (frame : SameOutside (layerWrites a) m v) {i : ℕ}
    (left : countBase a (a.depth+1) ≤ i) (right : i < linkBase a 1) : v i = m i := by
  have high := g.high
  exact frame _ (Finset.notMem_union.mpr ⟨regs_low (by (unfold countBase at left; omega)),by
    simp only [Finset.mem_union,Finset.mem_Ico]; omega⟩)

end LinftySVP.Layered.Main.Impl.Terminal.Heavy
