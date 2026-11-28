import LinftySVP.Layered.Impl.Merge.Work
import LinftySVP.Layered.Impl.Merge.Cursor
import LinftySVP.Layered.Impl.Merge.ReportTest

/-! The stable index and the retained prefix live in the interval between
the spill bank and the child's backlink. The limit call only extends its right end. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Parked
open Algorithm Structured Kit Model
open private Difference.high_clear from LinftySVP.Layered.Impl.Merge.Append
set_option maxRecDepth 8192

theorem base_output (A : Instance) : A.w.ptr ≤ A.b ∧ 257 < A.base ∧ A.base ≤ A.output := by
  have w := A.w.above
  dsimp [Instance.output,Instance.ids,Instance.offsets,Instance.base,Instance.b,Frame.start]; omega

theorem small (w : Window) : StartBank.writes ⊆ footprint w :=
  (by decide : StartBank.writes ⊆ Finset.range 258).trans Finset.subset_union_left

theorem guard_fit (A : Instance) (sz : A.size) (fit : A.ys.length ≤ Lcap A.n) : GuardRound.writes A.child A.b ⊆ footprint A.w := by
  have child := A.child_fit sz
  exact GuardRound.parent_subset _ (base_output A).1 (A.split sz fit).2.2.2.2.1 child.1 (child.1.symm ▸ child.2.2)

theorem work_fit (A : Instance) (sz : A.size) (fit : A.ys.length ≤ Lcap A.n) : Work.writes A ⊆ footprint A.w :=
  Finset.union_subset ((by decide : {25,ctl} ⊆ StartBank.writes).trans (small _))
    (Finset.union_subset (guard_fit A sz fit) ((by decide : GuardBranches.workWrites ⊆ Finset.range 258).trans Finset.subset_union_left))

private theorem apart {A : Instance} {i : ℕ} (lo : A.base ≤ i) (hi : i < A.child.ptr-1) : i ∉ GuardRound.writes A.child A.b := by
  have high := (base_output A).2.1
  have base : A.base=A.b+31 := rfl
  intro mem
  rcases Finset.mem_union.mp mem with core|bank
  · rcases Finset.mem_union.mp core with prep|child
    · simp only [PrepareGuard.writes,PrepareGuard.tailWrites,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,
        cellRange,Finset.mem_Ico] at prep; omega
    · simp only [footprint,Finset.mem_union,Finset.mem_range,Finset.mem_Ico] at child; omega
  · have lt := Finset.mem_range.mp ((by decide : ResumeGuard.written ⊆ Finset.range 258) bank); omega

abbrev limitWrites (A : Instance) (len : ℕ) :=
  GuardRound.writes A.child A.b ∪ insert 63 (Difference.writes (A.output+len*(2*A.n)) A.n)

theorem from_work {A : Instance} {m z} (f : SameOutside (Work.writes A) m z) {i} (lo : A.base ≤ i) (hi : i < A.child.ptr-1) :
    z i = m i := by
  have bh := (base_output A).2.1
  apply f
  have inbank : i ∉ (Finset.range 258) := fun h => by have := Finset.mem_range.mp h; omega
  exact fun h => (Finset.mem_union.mp h).elim (fun s => inbank ((by decide : {25,ctl} ⊆ Finset.range 258) s))
    (fun x => (Finset.mem_union.mp x).elim (apart lo hi) (fun s => inbank ((by decide : GuardBranches.workWrites ⊆ Finset.range 258) s)))

theorem from_limit {A : Instance} {m z len} (f : SameOutside (limitWrites A len) m z) {i}
    (lo : A.base ≤ i) (hi : i < A.child.ptr-1) (old : i < A.output+len*(2*A.n)) : z i=m i := by
  have bh := (base_output A).2.1
  apply f
  rw [Finset.mem_union,Finset.mem_insert,not_or,not_or]
  exact ⟨apart lo hi,by omega,Difference.high_clear (by omega) (.inl old)⟩

theorem retained_end {A : Instance} (fit : A.ys.length ≤ Lcap A.n) {acc m} (h : Buffer.Stored A acc m) :
    A.output+acc.length*(2*A.n) ≤ A.child.ptr-1 := by
  have p := A.addresses acc.length fit h.cap
  rw [Nat.mul_comm (2*A.n)] at p; omega

theorem limit_fit (A : Instance) (sz : A.size) (fit : A.ys.length ≤ Lcap A.n) (len : ℕ) (cap : len ≤ Lcap A.n) :
    limitWrites A len ⊆ footprint A.w := by
  have base := base_output A
  have high := A.w.above
  let dest := A.output+len*(2*A.n)
  have src : A.w.ptr ≤ dest := by dsimp [dest,Instance.output,Instance.ids,Instance.offsets,Instance.base]; omega
  have tail := A.addresses len fit cap
  rw [Nat.mul_comm (2*A.n)] at tail
  have pg := workspace_room A.a (nr:=0) (out:=1) (Nat.zero_le _) (Implementation.ClosureThreshold.Lmax_pos A.n)
  have stride : 2*A.n ≤ page A.n A.a.S := by simp only [Nat.mul_one] at pg; exact (Nat.le_add_left ..).trans ((Nat.le_succ _).trans pg)
  have size := sz.1
  change A.b+5*page A.n A.a.S ≤ A.w.hi at size
  have child : A.child.ptr=A.b+page A.n A.a.S := by simp [Instance.child,childWindow,Window.atOffset,Nat.one_mul,Instance.b,Frame.start]
  have endAt : dest+2*A.n ≤ A.w.hi := by dsimp [dest]; omega
  apply Finset.union_subset (guard_fit A sz fit)
  intro i mem
  by_cases b : i < 258
  · exact Finset.mem_union_left _ (Finset.mem_range.mpr b)
  · have d : i ∈ Difference.writes dest A.n := (Finset.mem_insert.mp mem).resolve_left (by omega)
    have interval : dest ≤ i ∧ i < dest+2*A.n := by
      by_contra! bad
      exact Difference.high_clear (by omega) (by omega) d
    exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨src.trans interval.1,interval.2.trans_le endAt⟩)

theorem test_fit (w : Window) : ReportTest.writes ⊆ footprint w :=
  (by decide : ReportTest.writes ⊆ Finset.range 258).trans Finset.subset_union_left

theorem test_live {A : Instance} {m z : Memory} {p : ℕ} (h : Bank.Live A m)
    (f : SameOutside ReportTest.writes m z) (ptr : z 70 = (p:ℤ)) (pr : p ≤ A.w.hi)
    (status : z 66 = Retention.stop (Draw.read z)) (ten : 10 ≤ (A.w.env 0).width) : Bank.Live A z := by
  have base := A.w.above
  have hi {i : ℕ} (above : 256 < i) := f i (fun s => by have := Finset.mem_range.mp ((by decide : ReportTest.writes ⊆ Finset.range 257) s); omega)
  have p := h.packet
  refine ⟨⟨(f 0 (by decide)).trans p.base,(f 1 (by decide)).trans p.brkReg,(f 2 (by decide)).trans p.top,
    (hi (by decide)).trans p.brk,p.room,(hi (by omega)).trans p.head,fun i lt => (hi (by omega)).trans (p.word i lt)⟩,
    Bank.pins_keep h.pins f (by decide),Bank.widths_keep h.widths f ?_⟩
  intro r hr mem
  have sub : (Machine.savedRegs.map Fin.val).toFinset ∩ ReportTest.writes ⊆ {66,70} := by decide
  have rmem := sub (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩),mem⟩)
  rcases Finset.mem_insert.mp rmem with eq|last
  · rw [eq,status]; unfold Draw.read; split
    · exact (by decide : bits (-3:ℤ) ≤ 10).trans ten
    · exact Nat.zero_le _
  · rw [Finset.mem_singleton.mp last,ptr]; exact Rank.address_word A.w pr

end LinftySVP.Layered.Main.Impl.Merge.Parked
