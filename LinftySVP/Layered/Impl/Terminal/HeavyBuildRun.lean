import LinftySVP.Layered.Impl.Terminal.HeavyLeaves
import LinftySVP.Layered.Impl.Terminal.HeavyClasses
import LinftySVP.Layered.Impl.Terminal.HeavyParkedTable

/-! All six heavy-group stages, from the sorted right occurrence records
and original ID masks to same-run counts and selectable links for every root
bound. The original parent window is the envelope of the entire path. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
open Algorithm Structured Model Kit Termination Search
open private Machine.nextLayer from LinftySVP.Layered.Impl.Terminal.Buckets

variable {w : Window} {N n st : ℕ} {xs : List (Fin N)} {a : Stable.Arena w N (2^n) st xs.length} {p : Page a}

def Built (p : Page a) (key : Fin N → Fin (2^n)) (m : Memory) : Prop :=
  ∀ v, TableSame (arena p) m v → ∀ u : ClassVector 2 n, let tree := buildPackedRecordQueryTree (records key xs)
    Stored w v tree u ((arena p).linkAt n u.code.val) ∧
      v ((arena p).countAt n u.code.val) = ((tree.query u).length : ℤ)

private theorem build_layers {m : Memory} (key : Fin N → Fin (2^n)) (distinct : xs.Nodup)
    (depth : p.depth=n) (h : Leaves p key m) :
    ∃ u k, Steps w (Machine.seqs [block layerHeader,Machine.counted 161 Machine.nextLayer]) m u k ∧
      k ≤ 4+((31*2^n+17)*n+3) ∧ SameOutside (layerHeadRegs ∪ layerWrites (arena p)) m u ∧ Built p key u := by
  let A := arena p
  have countRoom := p.countEnd; have linkRoom := p.linkEnd; have links := p.idSpace
  have start := p.before; have low := p.low; have recs := a.recordEnd; have masks := p.afterMasks; have offsets := a.offsetEnd
  have area := p.room
  obtain ⟨geom,fit,bucketRoom⟩ := table_room p depth
  have bound := distinct.length_le_card
  rw [Fintype.card_fin] at bound
  obtain ⟨head,f,dim,one⟩ := layer_header h.buckets.fields
  let v := evalBlock layerHeader m
  have high (i : ℕ) (hi : 256 < i) := f i (by simp [layerHeadRegs]; omega)
  have stage : Pass.Stage v A.counts A.links A.pitch 1 :=
    ⟨(f 141 (by decide)).trans h.buckets.countsPtr,(f 157 (by decide)).trans h.links,(f 140 (by decide)).trans h.buckets.size,one,
      (f 240 (by decide)).trans h.buckets.fields.constants.zero,(f 241 (by decide)).trans h.buckets.fields.constants.one,
      (f 242 (by decide)).trans h.buckets.fields.constants.two,(f 243 (by decide)).trans h.buckets.fields.constants.three⟩
  let hist := records key xs
  have bins (i : ℕ) (hi : i<A.pitch) : v (A.counts+i)=(histogramAt hist i : ℤ) := by
    change i<2^n at hi
    rw [show histogramAt hist i=_ from histogram_count key xs ⟨i,hi⟩]
    exact (high _ (by change 256 < p.counts+i; omega)).trans (h.buckets.counts ⟨i,hi⟩)
  have ordered : StableBuckets A v (histogram hist) 0 := by
    intro c
    let represented (ys : List (Fin N)) := ∃ start : ℕ, v (a.offsets+(0+c.code.val))=(start : ℤ) ∧
      start+ys.length ≤ N ∧ ∀ i : Fin ys.length, v (a.ids+(start+i.val))=((ys.get i).val : ℤ)
    change represented (FiniteTable.lookup (histogram (records key xs)) c)
    apply Eq.mpr (congrArg represented (histogram_bucket key xs c))
    let digits := fun i => (key i).val
    let off := Stable.start digits xs c.code.val
    obtain ⟨address,values⟩ := h.buckets.contents c.code
    have out : v (a.offsets+c.code.val)=(off : ℤ) := (high _ (by omega)).trans address
    refine ⟨off,by simpa only [Nat.zero_add] using out,(Stable.end_le digits xs _).trans bound,fun i => ?_⟩
    have loId : 256 < a.ids := fit.2.2.1
    exact (high (a.ids+(off+i.val)) (Nat.lt_of_lt_of_le loId (Nat.le_add_right ..))).trans (values i)
  have leaves (i : ℕ) (hi : i<A.pitch) :
      v (A.linkAt 0 i) = (A.ids : ℤ)+v (A.offsets+i) := by
    change v (p.links+3*(0*(2^n)+i)) = (a.ids : ℤ)+v (a.offsets+i)
    have loLink : 256 < p.links := fit.1
    have loOff : 256 < a.offsets := by have loCount : 257 < p.counts := geom.high; omega
    rw [Nat.zero_mul,Nat.zero_add,high (p.links+3*i) (by omega),high (a.offsets+i) (by omega)]
    exact h.first i hi
  have nreg : v 161=A.depth := dim.trans (congrArg Nat.cast depth)
  obtain ⟨u,k,run,b,g,out⟩ := histogram_parked (a := A) hist (ids_nodup key distinct) geom fit bucketRoom stage nreg bins ordered leaves
  change k ≤ (31*2^n+17)*n+3 at b
  exact ⟨u,_,head.seq (run.seq (Steps.skip w u)),by omega,f.union_trans g,out⟩

def buildWrites (p : Page a) := histogramWrites p.counts (2^n) ∪ scatterArea a.offsets a.ids xs.length (2^n) ∪
  leafWrites p.links (2^n) ∪ (layerHeadRegs ∪ layerWrites (arena p))

theorem build_buckets (p : Page a) (key : Fin N → Fin (2^n)) (depth : p.depth=n) (distinct : xs.Nodup)
    {m : Memory} (fields : Fields p m) (rows : Stable.InputRows xs a key m) :
    ∃ u k, Steps w Machine.buildBuckets m u k ∧ k ≤ stageSteps n xs.length ∧
      SameOutside (buildWrites p) m u ∧ Built p key u := by
  obtain ⟨v,k₁,count,b₁,f,counts⟩ := counting_path p key fields rows
  obtain ⟨t,k₂,sort,b₂,g,buckets⟩ := scatter_run key counts
  have bound := distinct.length_le_card
  rw [Fintype.card_fin] at bound
  obtain ⟨y,k₃,link,b₃,h,leaves⟩ := leaf_links key bound buckets
  obtain ⟨u,k₄,tree,b₄,last,out⟩ := build_layers key distinct depth leaves
  rw [buildBuckets_text]
  refine ⟨u,_,count.seq (sort.seq (link.seq tree)),?_,(((f.union_trans g).union_trans h).union_trans last),out⟩
  change _ ≤ 8+(6*(2^n)+3)+13+(15*xs.length+3)+7+(9*(2^n)+3)+11+(18*xs.length+3)+6+
    (9*(2^n)+3)+4+((31*(2^n)+17)*n+3)
  omega

end LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
