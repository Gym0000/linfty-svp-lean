import LinftySVP.Layered.Impl.Terminal.HeavyCountHeads

/-! Zero and histogram passes in sequence, from the parked group slots.
Every right ID increments the cell selected by its own original mask. -/

namespace LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
open Algorithm Structured Model Kit Termination
set_option maxRecDepth 6500
variable {w : Window} {N C st : ℕ} {xs : List (Fin N)} {a : Stable.Arena w N C st xs.length} {p : Page a}

def histogramRegs : Finset ℕ := zeroRegs ∪ insert 143 Stable.Fill.regs ∪ countRegs ∪
  insert 143 (insert ctl Stable.Histogram.regs)
def histogramWrites (base C : ℕ) := histogramRegs ∪ Finset.Ico base (base+C)

theorem keep_fields {m u : Memory} (h : Fields p m) {D : Finset ℕ} {lo hi : ℕ}
    (f : SameOutside (D ∪ Finset.Ico lo hi) m u) (heap : p.spill+44 ≤ lo)
    (low : D ⊆ Finset.range 257) (reg : Disjoint (Finset.Icc 240 244) D) : Fields p u := by
  have above := p.low
  apply h.keep
  · intro i ix; have cap := (Finset.mem_Icc.mp ix).2
    exact f i (Finset.notMem_union.mpr ⟨Finset.disjoint_left.mp reg ix,by simp [Finset.mem_Ico]; omega⟩)
  · intro i bound
    have ne : p.spill+i ∉ D := fun x => by have := Finset.mem_range.mp (low x); omega
    exact f _ (by simp [ne,Finset.mem_Ico]; omega)

structure Counts (p : Page a) (key : Fin N → Fin C) (m : Memory) : Prop where
  fields : Fields p m
  input : Stable.InputRows xs a key m
  pitch : m 140=C
  base : m 141=p.counts
  stop : m 145=((st+xs.length : ℕ) : ℤ)
  source : m 146=a.records
  masks : m 147=a.masks
  bins : ∀ c : Fin C, m (p.counts+c.val)=((Stable.bucket (fun i => (key i).val) xs c.val).length : ℤ)

theorem counting_path (p : Page a) (key : Fin N → Fin C) {m : Memory} (h : Fields p m) (rows : Stable.InputRows xs a key m) :
    ∃ u k, Steps w counting m u k ∧ k ≤ 6*C+15*xs.length+27 ∧ SameOutside (histogramWrites p.counts C) m u ∧ Counts p key u := by
  have above := p.low; have span := p.before; have end_ := a.recordEnd; have hi := p.afterMasks
  have bounds := p.room; have off := a.offsetEnd
  have top : p.counts+C ≤ w.hi := by omega
  have low : 257<p.counts := by omega
  have stable (d : Finset ℕ) (sub : d ⊆ Finset.range 257) (i : ℕ) (hi : 256 < i) : i ∉ d := by
    intro mem; have := Finset.mem_range.mp (sub mem); omega
  obtain ⟨head,f,pitch,base,ptr,cnt⟩ := zero_header h
  obtain ⟨v,k₁,zeros,b₁,g,counts⟩ := Stable.Fill.path (w := w) .zeros 0 0 p.counts C (fun _ => 0) low
    (by simpa [Stable.Fill.Kind.stepSize] using top) ⟨by simpa using ptr,(f 240 (by decide)).trans h.constants.zero⟩
    ((f 241 (by decide)).trans h.constants.one) cnt (by intro h; cases h)
  change k₁ ≤ 6*C+3 at b₁
  let D := zeroRegs ∪ insert 143 Stable.Fill.regs
  have early : SameOutside (D ∪ Finset.Ico p.counts (p.counts+C)) m v := (f.union_trans g).mono (by
    intro i mem; simpa [D,Stable.Fill.writes,Stable.Fill.Kind.stepSize,or_assoc] using mem)
  have hv := keep_fields h early (by omega) (by decide) (by decide)
  have rv := rows_keep (p := p) rows (fun i hlow high => early i (by
    have no := stable D (by decide) i (by omega); simp [no,Finset.mem_Ico]; omega))
  have never (i : ℕ) (small : i ≤ 256) (ne : i ∉ insert 143 Stable.Fill.regs) := g i (by
    simp only [Stable.Fill.writes,Finset.mem_union,not_or]; exact ⟨ne,by simp [Finset.mem_Ico]; omega⟩)
  obtain ⟨read,f₂,start,stop,src,masks,remaining⟩ := count_header hv
  let x := evalBlock countHeader v
  have bank (i : ℕ) (ne : i ∉ countRegs) := f₂ i ne
  have fresh : Stable.InputRows xs a key x := rows_keep (p := p) rv (fun i hi _ => bank i (stable _ (by decide) _ (by omega)))
  have p₀ : x 140=C := (bank 140 (by decide)).trans ((never 140 (by decide) (by decide)).trans pitch)
  have m₀ : x 141=p.counts := (bank 141 (by decide)).trans ((never 141 (by decide) (by decide)).trans base)
  have regs : Stable.Histogram.Header a p.counts x := ⟨m₀,src,masks,(bank 241 (by decide)).trans hv.constants.one,
    (bank 242 (by decide)).trans hv.constants.two⟩
  have empty (c : Fin C) : x (p.counts+c.val)=0 := by
    rw [bank _ (stable _ (by decide) _ (by omega))]
    simpa [Stable.Fill.Kind.stepSize,Stable.Fill.Kind.val] using counts c.val c.isLt
  obtain ⟨u,k₂,loop,b₂,g₂,bins⟩ := Stable.Histogram.all_counts xs a key hi top regs fresh start remaining empty
  have prev := (early.union_trans f₂).union_trans g₂
  have final : SameOutside (histogramWrites p.counts C) m u := prev.mono (by
    intro i hi; simp only [histogramWrites,histogramRegs,D,Stable.Histogram.writes,Finset.mem_union] at hi ⊢; tauto)
  have kept (i : ℕ) (small : i≤256) (ne : i ∉ insert 143 (insert ctl Stable.Histogram.regs)) : u i=x i :=
    g₂ i (by simp only [Stable.Histogram.writes,Finset.mem_union,not_or]; exact ⟨ne,by simp [Finset.mem_Ico]; omega⟩)
  have result := head.seq (zeros.seq (read.seq (loop.seq (Steps.skip w u))))
  refine ⟨u,_,result,by change 8+(k₁+(13+(k₂+0))) ≤ _; omega,final,
    ⟨keep_fields h final (by omega) (by decide) (by decide),rows_keep (p := p) rows ?_,
     (kept 140 (by decide) (by decide)).trans p₀,(kept 141 (by decide) (by decide)).trans m₀,
     (kept 145 (by decide) (by decide)).trans stop,(kept 146 (by decide) (by decide)).trans src,
     (kept 147 (by decide) (by decide)).trans masks,bins⟩⟩
  intro i hlow high
  exact final i (by have ne := stable histogramRegs (by decide) i (by omega); simp [histogramWrites,ne,Finset.mem_Ico]; omega)

end LinftySVP.Layered.Main.Impl.Terminal.Heavy.Builder
