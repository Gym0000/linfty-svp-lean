import LinftySVP.Layered.Impl.Terminal.HeavyPage
import LinftySVP.Layered.Impl.Terminal.Table

/-! Decode any n-bit mask produced by the directory into the binary prefix
tree's exact class. Equality of source vectors is not used to identify IDs. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
open Algorithm Structured Model Kit Search PrefixRuntimeScheduler

def ofCode {n : ℕ} (v : Fin (2^n)) : ClassVector 2 n := (ClassVector.code_surjective 2 n v).choose
theorem read_code {n : ℕ} (v : Fin (2^n)) : (ofCode v).code=v := (ClassVector.code_surjective 2 n v).choose_spec

def records {N n : ℕ} (key : Fin N → Fin (2^n)) (xs : List (Fin N)) : List (PrefixRecord (Fin N) 2 n) :=
  xs.map fun i => ⟨i,ofCode (key i)⟩

theorem ids_nodup {N n : ℕ} (key : Fin N → Fin (2^n)) {xs : List (Fin N)} (h : xs.Nodup) :
    ((records key xs).map PrefixRecord.id).Nodup := by simpa [records,List.map_map,Function.comp_def] using h

theorem histogram_bucket {N n : ℕ} (key : Fin N → Fin (2^n)) (xs : List (Fin N)) (c : ClassVector 2 n) :
    FiniteTable.lookup (histogram (records key xs)) c = Stable.bucket (fun i => (key i).val) xs c.code.val := by
  rw [histogram_lookup]
  have iff (i : Fin N) : ofCode (key i)=c ↔ (key i).val=c.code.val := by
    constructor
    · intro h; exact congrArg Fin.val ((read_code (key i)).symm.trans (congrArg ClassVector.code h))
    · intro h; apply ClassVector.code_injective; rw [read_code]; exact Fin.ext h
  simp [records,Stable.bucket,List.filter_map,List.map_map,Function.comp_def,iff]

theorem histogram_count {N n : ℕ} (key : Fin N → Fin (2^n)) (xs : List (Fin N)) (i : Fin (2^n)) :
    histogramAt (records key xs) i.val = (Stable.bucket (fun j => (key j).val) xs i.val).length := by
  have at_ := tableValues_code (FiniteTable.map List.length (histogram (records key xs))) (ofCode i)
  simpa only [histogramAt,FiniteTable.lookup_map,histogram_bucket,read_code i] using at_

def arena {w N n st len} {a : Stable.Arena w N (2^n) st len} (p : Page a) : Heavy.Arena :=
  ⟨n,N,p.counts,p.links,a.offsets,a.ids⟩

theorem table_room {w N n st len} {a : Stable.Arena w N (2^n) st len} (p : Page a) (depth : p.depth=n) :
    Geometry (arena p) w ∧ (arena p).Fits w ∧ BucketRoom (arena p) := by
  have low := p.low; have start := p.before; have rows := a.recordEnd; have mask := p.afterMasks
  have counts := p.countEnd; have offsets := a.offsetEnd; have ids := p.idSpace; have links := p.linkEnd
  rw [depth] at counts links
  have co : p.counts ≤ a.offsets := (Nat.le_add_right ..).trans counts
  have oi : a.offsets ≤ a.ids := (Nat.le_add_right ..).trans offsets
  have pw : 0 ≤ (2:ℤ)^n := by positivity
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals simp only [arena,Heavy.Arena.pitch,countBase,linkBase] <;> omega

end LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
