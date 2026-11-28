import LinftySVP.Layered.Impl.Terminal.PortCatalog
import LinftySVP.Layered.Impl.Terminal.Navigate

namespace LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
open Algorithm Structured Model Kit Directory Seek.GroupView

theorem Fits.spill_limit {x : ScanPacket} (fit : x.Fits) :
    x.s+44 ≤ x.areas.incumbent ∧ x.areas.counts ≤ x.c.ptr-1 ∧ x.areas.records ≤ x.areas.counts := by
  have a := fit.head; have b := fit.incumbent; have c := fit.counts; have d := fit.links
  have e := fit.tableEnd; have f := fit.copy; have g := fit.masks
  exact ⟨by omega,d.trans ((Nat.le_add_right ..).trans e),by omega⟩

theorem LiveData.guard {x : ScanPacket} {d : Catalog x} {best : Candidate x.a.B} {left fee : ℕ} {m v : Memory}
    (h : LiveData d best left m) (fit : x.Fits)
    (ret : Budget.ReturnState x.req x.w x.c x.areas.incumbent (2*x.a.n) left fee m v) : LiveData d best (left-fee) v := by
  have ⟨_,top,order⟩ := fit.spill_limit
  have lim := prefix_end x best fit
  have cut := fit.split; have tmp := fit.head
  have saved (j : ℕ) (lo : x.s ≤ j) (hi : j < x.areas.counts) (off : j≠x.s+3) := ret.saved j lo (by change j < x.c.ptr-1; omega) off
  have room := fit.spill_limit.1
  refine ⟨h.wallet.debited ret (by change x.s+3 < x.c.ptr-1; omega),fun j hj => (saved _ (by omega) (by omega) (by omega)).trans (h.prefix_ j hj),
    h.backing.keep fit (fun e he => ?_) (fun j a b => saved j (by omega) b (by omega)),(Nat.sub_le ..).trans h.cap⟩
  have idx := d.field_index e he
  exact saved _ (by omega) (by omega) (by omega)

theorem LiveData.updated {x : ScanPacket} {d : Catalog x} {old best : Candidate x.a.B} {left fee : ℕ} {m v : Memory}
    (h : LiveData d old left m) (fit : x.Fits)
    (wallet : Wallet x.a x.w x.req x.areas.incumbent (2*x.a.n) (left-fee) v)
    (pre : Packet.Stored v x.areas.template (Report.prefixWords x.a best))
    (saved : ∀ t, x.s ≤ t → t < x.c.ptr-1 → t≠x.s+3 →
      (t < x.areas.incumbent ∨ x.areas.incumbent+4*x.a.n ≤ t) → v t=m t) : LiveData d best (left-fee) v := by
  obtain ⟨room,cap,ord⟩ := fit.spill_limit
  have split := fit.split
  refine ⟨wallet,pre,h.backing.keep fit (fun e he => ?_) (fun j lo hi => saved _ (by omega) (by omega) (by omega) (by omega)),
    (Nat.sub_le ..).trans h.cap⟩
  have idx := d.field_index e he
  exact saved _ (by omega) (by omega) (by omega) (by omega)

private def beginRegs := loadWrites GroupCount.openFields ∪ ({145,4,16,18,25,245,ctl}:Finset ℕ) ∪ GroupCount.groupRegs

theorem outside_nav {s i : ℕ} (low : 257 < s) (space : i ≤ 2 ∨ 257 < i)
    (off : i < s+4 ∨ (s+6 < i ∧ i < s+20) ∨ s+27 < i) : i ∉ navWrites s ∪ GroupCount.beginWrites s := by
  have nr : i ∉ navRegs ∧ i ∉ beginRegs := by
    rcases space with a|a
    · interval_cases i <;> decide
    · have bv : navRegs ⊆ Finset.range 257 ∧ beginRegs ⊆ Finset.range 257 := by decide
      exact ⟨fun h => by have := Finset.mem_range.mp (bv.1 h); omega,fun h => by have := Finset.mem_range.mp (bv.2 h); omega⟩
  have heap : i ∉ mutableSlots s := by simp only [mutableSlots,Finset.mem_insert,Finset.mem_singleton]; omega
  have slots : i ∉ ({s+21,s+22,s+23,s+20,s+26,s+27,s+4}:Finset ℕ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have br := Finset.notMem_union.mp nr.2
  have begin_ : i ∉ GroupCount.beginWrites s := Finset.notMem_union.mpr ⟨br.1,Finset.notMem_union.mpr ⟨br.2,slots⟩⟩
  exact Finset.notMem_union.mpr ⟨Finset.notMem_union.mpr ⟨nr.1,heap⟩,begin_⟩

theorem LiveData.navigation {x : ScanPacket} {d : Catalog x} {b : Candidate x.a.B} {credit : ℕ} {m v : Memory}
    (h : LiveData d b credit m) (fit : x.Fits) (fr : SameOutside (navWrites x.s ∪ GroupCount.beginWrites x.s) m v) : LiveData d b credit v := by
  have low := fit.low; have ptr := x.w.above; have tmp := fit.head
  apply h.keep fit
  · intro j hj; exact fr _ (outside_nav low (Or.inl hj) (by omega))
  · intro j lo hi; exact fr _ (outside_nav low (Or.inr (by omega)) (Or.inl hi))
  · intro e he; have idx := d.field_index e he; exact fr _ (outside_nav low (Or.inr (by omega)) (by omega))
  · intro j lo _; exact fr _ (outside_nav low (Or.inr (by omega)) (by omega))

end LinftySVP.Layered.Main.Impl.Terminal.Termination.ScanPacket
