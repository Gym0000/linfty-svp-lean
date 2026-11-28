import LinftySVP.Layered.Impl.Merge.BucketScatter

/-! Complete physical index construction from the right rows. The producer
and the cached query layer use the same occurrence type and the same heap. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Bucket
open Algorithm Structured Kit Model Search Moments PrefixRuntimeScheduler

private theorem extend {p k q j} (lo : q ≤ p) (hi : p+k ≤ q+j) : touched p k ⊆ touched q j := by
  intro x hx
  rcases Finset.mem_union.mp hx with reg|cell
  · exact reg_in reg
  · obtain ⟨l,u⟩ := Finset.mem_Ico.mp cell
    exact cell_in (by omega) (by omega)

private theorem regFrame {p k} : regs ⊆ touched p k := Finset.subset_union_left

theorem build_steps {w : Window} {n} (r : Key.Radius) (Y : OccurrenceList (Vec n))
    (l : Layout w n Y.length) (m : Memory) (source : Source r Y l m)
    (B : ℕ) (sz : ∀ i j, Key.Size r (Y.value i j) B) (wide : 2*B+5 ≤ (w.env 0).width) :
    let t := histogram (InternalWork.occurrenceRecords Y (ternary r.value))
    let a := Lookup.Arena.mk (3^n) l.starts l.pool l.rows (2*n) Y.length
    ∃ z k, Steps w Machine.buildBuckets m z k ∧ k ≤ 15*3^n+(52*n+33)*Y.length+24 ∧
      SameOutside (touched l.hist (3^n+3^n+Y.length)) m z ∧
      Layers.Reads z l.hist (3^n) (tableValues (FiniteTable.map List.length t)) ∧ Layers.Buckets a z t 0 := by
  let C := 3^n
  let M := Y.length
  let front := touched l.hist C
  let back := touched l.starts (C+M)
  let allCells := touched l.hist (C+C+M)
  have high := l.above
  have fit := l.apart
  have cp : 0 < C := by dsimp [C]; positivity
  have start : l.starts = l.hist+C := rfl
  have ids : l.pool = l.starts+C := rfl
  have cap : l.pool+M ≤ w.hi := l.room
  have mid : 256 < l.hist := by omega
  have raw : l.hist ≤ l.starts := by omega
  have mfit : M ≤ w.hi := by omega
  have top : l.hist+C ≤ w.hi := by omega
  have stride : 2*n ≤ w.hi := by
    have pw : n < 2^n := Nat.lt_two_pow_self
    have bigger : 2^n ≤ C := Nat.pow_le_pow_left (by decide) n
    omega
  let a := evalBlock clearHead m
  obtain ⟨ha,fa,ah,ac,ap⟩ := clear_head (w := w) l.hist C top mid source.constants.zero source.cap source.starts
  have aSrc := source.transfer (p := l.hist) (k := C) le_rfl (fa.mono regFrame)
  obtain ⟨b,i,ab,ic,fb,bh,clear⟩ := clear_pass l.hist C mid top aSrc.constants.zero aSrc.constants.one ah ap ac
  have first : SameOutside front m b := (fa.mono regFrame).trans fb
  have bSrc := source.transfer le_rfl first
  let c := evalBlock histHead b
  obtain ⟨hc,fc,cc,cr⟩ := hist_head (w := w) M l.rows mfit high (by omega) bSrc.constants.zero bSrc.count bSrc.data
  have fc' : SameOutside front b c := fc.mono ((show ({111,113} : Finset ℕ) ⊆ regs by decide).trans regFrame)
  have cSrc := bSrc.transfer le_rfl fc'
  have cHist := (fc 110 (by decide)).trans bh
  have cEmpty (j : ℕ) (hj : j < C) := (fc (l.hist+j) (by simp; omega)).trans (clear j hj)
  obtain ⟨d,j,cd,jc,fd,dh,hist⟩ := histogram_pass r Y l c cSrc cHist cr cc cEmpty B sz wide
  have frontDone : SameOutside front m d := first.trans (fc'.trans fd)
  have dSrc := source.transfer le_rfl frontDone
  let e := evalBlock sumHead d
  obtain ⟨he,fe,ec,ep,eq,ev⟩ := sum_head (w := w) l.hist C mid top dSrc.constants.zero dh dSrc.cap dSrc.starts
  have eHist (b : Fin C) := (fe (l.hist+b.val) (by
    simp only [regs,Key.keyWrites,Key.writes,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_Icc,not_or,show ctl = 256 from rfl]; omega)).trans (hist b)
  obtain ⟨f,k,ef,kc,ff,ends⟩ := ends_pass (w := w) (BucketPlan.keys r Y) l.hist mid (by omega)
    mfit ((fe 13 (by decide)).trans dSrc.constants.one) ep eq ev ec eHist
  have half : SameOutside back d f := (fe.mono regFrame).trans
    (ff.mono (extend (by omega) (by omega)))
  have fSrc := dSrc.transfer raw half
  let g := evalBlock scatterHead f
  obtain ⟨hg,fg,gc,gp⟩ := scatter_head (w := w) M l.rows (2*n) high (fit.trans (by omega)) mfit stride
    fSrc.constants.zero fSrc.count fSrc.data fSrc.stride
  have gSrc := fSrc.transfer (k := C+M) raw (fg.mono regFrame)
  have gEnds (b : Fin C) := (fg (l.starts+b.val) (by
    simp only [regs,Key.keyWrites,Key.writes,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_Icc,not_or,show ctl = 256 from rfl]; omega)).trans (ends b)
  obtain ⟨z,q,gz,qc,fz,offset,placed⟩ := scatter_pass r Y l g gSrc gc gp gEnds B sz wide
  have backDone : SameOutside back d z := half.trans ((fg.mono regFrame).trans fz)
  have trace := ha.seq (ab.seq (hc.seq (cd.seq (he.seq (ef.seq (hg.seq (gz.seq (Steps.skip w z))))))))
  have frontIncl : front ⊆ allCells := extend le_rfl (by omega)
  have backIncl : back ⊆ allCells := extend (by omega) (by omega)
  refine ⟨_,_,trace,?_,(frontDone.mono frontIncl).trans (backDone.mono backIncl),?_,
    BucketPlan.buckets_of_positions r Y l.starts l.pool l.rows _ z offset placed⟩
  · change 3+(i+(2+(j+(4+(k+(3+(q+0))))))) ≤ _
    dsimp only [C,M] at ic jc kc qc
    nlinarith only [ic,jc,kc,qc]
  · intro i hi
    have keep := backDone (l.hist+i) (heap_fixed (by omega) (.inl (by change i < C at hi; omega)))
    rw [keep,BucketPlan.histogram_count r Y ⟨i,hi⟩]
    exact hist ⟨i,hi⟩

/-- Feed the new histogram to the proven suffix passes. No stored table or
list of keys is needed on entry. -/
theorem build_index {w : Window} {n} (r : Key.Radius) (Y : OccurrenceList (Vec n))
    (l : Layout w n Y.length) (m : Memory) (source : Source r Y l m) (base B : ℕ)
    (address : l.hist = base+n*3^n) (high : 256 < base)
    (sz : ∀ i j, Key.Size r (Y.value i j) B) (wide : 2*B+5 ≤ (w.env 0).width) :
    let t := InternalWork.occurrenceTable Y (ternary r.value)
    let a := Lookup.Arena.mk (3^n) l.starts l.pool l.rows (2*n) Y.length
    ∃ z k, Steps w (.seq Machine.buildBuckets Machine.buildLayers) m z k ∧
      k ≤ 15*3^n+(52*n+33)*Y.length+24 + (n*(15*3^n+12)+6) ∧
      SameOutside (touched l.hist (3^n+3^n+Y.length) ∪ Layers.tableWrites base n (3^n)) m z ∧
      Lookup.Stored a z t base 0 := by
  obtain ⟨u,k,first,kc,keep,hist,bucket⟩ := build_steps r Y l m source B sz wide
  have src := source.transfer le_rfl keep
  have starts : l.starts = base+(n+1)*3^n := by simp [Layout.starts,address,Nat.succ_mul,Nat.add_assoc]
  have fit := l.room
  have cp : 0 < (3:ℕ)^n := by positivity
  have rstart : l.starts ≤ w.hi := by dsimp [Layout.starts]; omega
  obtain ⟨z,j,second,jc,last,stored⟩ := Layers.build_occurrence_steps Y (ternary r.value) w u
    base l.starts l.pool l.rows (2*n) src.starts starts src.cap src.dim src.constants.zero src.constants.one
    src.constants.three high rstart (Nat.le_add_right ..) (by omega) (address ▸ hist) bucket
  exact ⟨_,_,first.seq second,Nat.add_le_add kc jc,(keep.mono Finset.subset_union_left).trans
    (last.mono Finset.subset_union_right),stored⟩

end LinftySVP.Layered.Main.Impl.Merge.Bucket
