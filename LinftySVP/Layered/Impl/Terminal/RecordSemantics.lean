import LinftySVP.Layered.Impl.Terminal.OccurrenceBody
import LinftySVP.Layered.Impl.Terminal.RecordHeader

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
open Algorithm Structured Model Kit Termination
open private Machine.occurrence from LinftySVP.Layered.Impl.Terminal.Index
variable {x : ScanPacket}

def Filled (x : ScanPacket) (len : ℕ) (m : Memory) := ∀ i : Fin x.total, i.val < len →
    m (x.areas.records+2*i.val)=(key x i : ℤ) ∧ m (x.areas.records+2*i.val+1)=(i.val : ℤ) ∧ m (x.areas.masks+i.val)=(mask x i : ℤ)

def fillArea (x : ScanPacket) := registers ∪ (Finset.Ico x.areas.records (x.areas.records+2*x.total) ∪
  Finset.Ico x.areas.masks (x.areas.masks+x.total))

private theorem wrote_subset (x : ScanPacket) (i : Fin x.total) : changed x i.val ⊆ fillArea x := by
  intro j hj
  rcases Finset.mem_union.mp hj with reg|cell
  · exact Finset.mem_union_left _ reg
  · apply Finset.mem_union_right
    simp only [Finset.mem_insert,Finset.mem_singleton] at cell
    simp only [Finset.mem_union,Finset.mem_Ico]; omega

private theorem grow {x : ScanPacket} (i : Fin x.total) {m u : Memory} (fit : x.Fits) (f : SameOutside (changed x i.val) m u)
    (before : Filled x i.val m) (after : Result x i u) : Filled x (i.val+1) u := by
  have b := bounds x fit; have s := fit.low; have pos := b.start; have area := b.records; have end_ := i.isLt
  have keep (j : ℕ) (hi : 257 < j) (off : j≠x.areas.records+2*i.val ∧ j≠x.areas.records+2*i.val+1 ∧ j≠x.areas.masks+i.val) := f j (by
    have reg : j ∉ registers := fun h => by have := Finset.mem_range.mp ((by decide : registers ⊆ Finset.range 257) h); omega
    simp [changed,reg,off.1,off.2.1,off.2.2])
  intro t ht
  by_cases eq : t=i
  · subst t; exact ⟨after.key,after.id,after.mask⟩
  · have ne := fun e : t.val=i.val => eq (Fin.ext e)
    obtain ⟨k,id,bits⟩ := before t (by omega)
    exact ⟨(keep _ (by omega) (by omega)).trans k,(keep _ (by omega) (by omega)).trans id,(keep _ (by omega) (by omega)).trans bits⟩

theorem labels_checked (x : ScanPacket) (j : Fin x.a.n) {m : Memory} (ready : Prepared x j m) (fit : x.Fits)
    (wide : stdWidth x.a ≤ x.w.width) (width : Widths x) (pivot : Model.pivot x.grid.gamma.u=some j) (small : x.grid.gamma.u j < x.grid.gamma.p) :
    ∃ u k, Steps x.w Machine.labelRecords m u k ∧ k ≤ labelFuel x.a.n x.total ∧
      SameOutside (recordWrites x.areas.records x.areas.masks x.total) m u ∧ Filled x x.total u := by
  let I := fun i t => Tape x j t ∧ Bank x j t ∧ Cursor x i t ∧ Filled x i t
  have b := bounds x fit; have low := fit.low; have left := b.start; have right := b.records; have fin := b.masks; have cap := b.cofactorEnd
  have old := x.w.above
  have end_ (i : ℕ) (hi : 257 < i) : i ∉ registers := fun h => by have := Finset.mem_range.mp ((by decide : registers ⊆ Finset.range 257) h); omega
  have stable (i : ℕ) (t : Memory) (a : ℕ) (v : ℤ) (at_ : a=(140 : Fin 256).val ∨ a=ctl) (data : I i t) : I i (t.update a v) := by
    obtain ⟨tape,reg,c,filled⟩ := data
    have same (q : ℕ) (ne : q≠140 ∧ q≠256) : (t.update a v) q=t q := by
      rcases at_ with rfl|rfl <;> simp [Finsupp.update_apply,show ctl=256 by rfl,ne.1,ne.2]
    refine ⟨tape.keep (fun q lo _ => same q (by omega)) (fun q _ => same _ (by omega)),
      reg.keep (fun q h => same q (by simp [bankRegs] at h; omega)),
      ⟨(same _ (by decide)).trans c.id,(same _ (by decide)).trans c.current,(same _ (by decide)).trans c.output,(same _ (by decide)).trans c.masks⟩,?_⟩
    intro ix h; obtain ⟨key,id,mask⟩ := filled ix h
    exact ⟨(same _ (by omega)).trans key,(same _ (by omega)).trans id,(same _ (by omega)).trans mask⟩
  have step (idx : ℕ) (active : idx < x.total) (t : Memory) (data : I idx t) (_ : t 140=((x.total-idx : ℕ):ℤ)) (_ : t 241=1) :
      ∃ u k, Steps x.w Machine.occurrence t u k ∧ k ≤ 37*x.a.n+45 ∧ SameOutside (fillArea x) t u ∧ I (idx+1) u := by
    obtain ⟨tape,bank,c,filled⟩ := data
    let i : Fin x.total := ⟨idx,active⟩
    obtain ⟨u,k,body,cost,f,out⟩ := occurrence x j i tape bank c fit width wide pivot small
    have keep (z : ℕ) (reg : z ∉ registers) (avoid : z≠x.areas.records+2*idx ∧ z≠x.areas.records+2*idx+1 ∧ z≠x.areas.masks+idx) := f z (by
      change z ∉ registers ∪ {x.areas.records+2*idx,x.areas.records+2*idx+1,x.areas.masks+idx}
      simp [reg,avoid.1,avoid.2.1,avoid.2.2])
    have nextBank := bank.keep (fun z hz => keep _ (Finset.disjoint_left.mp (by decide : Disjoint bankRegs registers) hz) (by
      have lim := Finset.mem_range.mp ((by decide : bankRegs ⊆ Finset.range 257) hz); omega))
    have input := tape.keep (fun z lo hi => keep z (end_ z (by omega)) (by omega)) (fun q _ => keep _ (end_ _ (by omega)) (by omega))
    exact ⟨u,k,body,cost,f.mono (wrote_subset x i),input,nextBank,out.next,grow i fit f filled out⟩
  obtain ⟨first,f,tape,bank,c,count⟩ := record_header x ready fit wide width small
  have smallReg (r : ℕ) (lo : r ≤ 256) (reg : r ∉ registers) : r ∉ fillArea x := by
    simp [fillArea,reg,Finset.mem_Ico]; omega
  obtain ⟨u,k,run,cost,g,_,_,_,filled⟩ := counted_rows (w := x.w) (r := 140) x.total (37*x.a.n+45) I
    (by change 256 < x.w.hi; omega) (by omega) (by decide) (smallReg _ (by decide) (by decide)) (smallReg _ (by decide) (by decide))
    stable step ⟨tape,bank,c,fun _ h => by omega⟩ count bank.constants.one
  have narrow : fillArea x ⊆ labelArea x.areas.records x.areas.masks x.total :=
    Finset.union_subset_union (by decide : registers ⊆ occurrenceBank) (Finset.Subset.refl _)
  have fr := f.union_trans (g.mono (Finset.insert_subset_insert 140 (Finset.insert_subset_insert ctl narrow)))
  change k ≤ (37*x.a.n+49)*x.total+3 at cost
  exact ⟨u,_,first.seq (run.seq (Steps.skip x.w u)),by unfold labelFuel; omega,fr,filled⟩

end LinftySVP.Layered.Main.Impl.Terminal.Directory.Occurrences
