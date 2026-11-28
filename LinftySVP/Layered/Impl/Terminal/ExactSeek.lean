import LinftySVP.Layered.Impl.Terminal.CheckedSeekSuffix
import LinftySVP.Layered.Impl.Terminal.PhysicalMotion
import LinftySVP.Layered.Impl.Terminal.Navigate

namespace LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
open Algorithm Structured Kit Termination Directory Search.Terminal

variable {w : Window} {n L R : ℕ}
def rowCost (n : ℕ) := 12*n+73

def ScanOutcome (d : GroupView w n L R) (fee dst : ℕ) (xs : List Radix.Record) (ps : List (Fin L × Fin R))
    (bank cost : ℕ) (m u : Memory) : Prop :=
  (SameOutside (navWrites d.tables.spill) m u ∧ ∃ (i k : ℕ) (hi : i < d.lefts.length) (r : Fin R),
    Ticket d i k u ∧ Addresses d.tables.spill (d.lhs+d.lefts[i].val*d.stride) (d.rhs+r.val*d.stride) u ∧
    k+1 ≤ d.maxRank ∧ ps=(d.lefts[i],r)::d.pairsFrom i (k+1) ∧
    cost+d.potential i (k+1)*rowCost n ≤ bank+rowCost n+3) ∨
  (SameOutside (navWrites d.tables.spill ∪ GroupCount.beginWrites d.tables.spill) m u ∧ ps=[] ∧
    GroupCount.Begins d.tables.spill n d.stop L fee dst d.stride xs u ∧ cost ≤ bank+21*GroupCount.Priced.firstSize xs+91)

theorem ScanOutcome.prepend {d : GroupView w n L R} {fee dst xs ps old new m v u t j} (f : SameOutside (navWrites d.tables.spill) m v)
    (pay : j+old ≤ new) (out : ScanOutcome d fee dst xs ps old t v u) : ScanOutcome d fee dst xs ps new (j+t) m u := by
  rcases out with ⟨g,i,k,hi,r,ticket,addr,cap,rest,price⟩|⟨g,empty,next,price⟩
  · exact Or.inl ⟨f.trans g,i,k,hi,r,ticket,addr,cap,rest,by omega⟩
  · exact Or.inr ⟨(f.mono Finset.subset_union_left).trans g,empty,next,by omega⟩

theorem ScanOutcome.control {d : GroupView w n L R} {fee dst xs ps b t m u} (out : ScanOutcome d fee dst xs ps b t m u) :
    ScanOutcome d fee dst xs ps b t m (u.update ctl 1) := by
  have cc : ctl ∈ navWrites d.tables.spill := Finset.mem_union_left _ (by decide : ctl ∈ navRegs)
  rcases out with ⟨g,i,k,h,r,ticket,addr,cap,rest,price⟩|⟨g,empty,next,price⟩
  · exact Or.inl ⟨g.update cc 1,i,k,h,r,ticket.control,addressed_control addr d.tables.low,cap,rest,price⟩
  · exact Or.inr ⟨g.update (Finset.mem_union_left _ cc) 1,empty,begins_back next d.tables.low,price⟩

theorem scan_subset (s : ℕ) : scanWrites s ⊆ navWrites s :=
  Finset.union_subset_union (by decide : scanBank ⊆ navRegs) (Finset.Subset.refl _)

theorem exact_seek (d : GroupView w n L R) {i k fee dst B : ℕ} {xs : List Radix.Record} {m : Memory}
    (env : GroupCount.Priced.Limits w d.tables.spill n (d.stop+xs.length) L d.storage.records fee B)
    (values : GroupCount.Priced.Values w (d.stop+xs.length) B xs) (target : dst ≤ w.hi)
    (ib : i ≤ d.lefts.length) (kb : k ≤ d.maxRank) (heap : Heap d m) (cur : Cursor d i k m) (suffix : Remainder d fee dst xs m) :
    ∃ u t, Steps w (.whilePos 178 NoPairs.stepBody) m u t ∧
      ScanOutcome d fee dst xs (d.pairsFrom i k) (d.potential i k*rowCost n) t m u := by
  have room := env.spill; have high := d.tables.low
  have top : ctl < w.hi := by change 256 < w.hi; omega
  have word := Merge.Rank.address_word w (by omega : 1 ≤ w.hi)
  generalize score : d.potential i k=q
  induction q using Nat.strong_induction_on generalizing i k m with
  | h q ih =>
    by_cases hi : i < d.lefts.length
    · obtain ⟨v,j,body,cost,f,act⟩ := physical_motion d heap cur hi kb
      have go : 0 < m (178 : Fin 256).val := by change 0 < m 178; rw [cur.live]; decide
      have width : bits (m 178) ≤ (w.env 0).width := cur.live ▸ word
      let back := v.update ctl 1
      have fr : SameOutside (scanWrites d.tables.spill) m back := f.update (includes _).2.2.2.2.2.2 1
      have nav := fr.mono (scan_subset _)
      cases act with
      | found ticket idx r addr bound list =>
        have zero : back 178=0 := by simp [back,Finsupp.update_apply,show ctl=256 by rfl,addr.exitSeek]
        have tail := Steps.whileDone (r := (178 : Fin 256)) (body := NoPairs.stepBody) (by change ¬0 < back 178; omega)
          top (show bits (back 178) ≤ _ from zero ▸ Nat.zero_le _)
        have scale := Nat.mul_le_mul_right (rowCost n) (potential_rank d i k)
        rw [score] at scale
        exact ⟨_,_,Steps.whileMore go top width body tail,Or.inl ⟨nav.update (Finset.mem_union_left _ (by decide : ctl ∈ navRegs)) 1,
          i,k,idx,r,ticket.control.control,addressed_control (addressed_control addr high) high,bound,list,by unfold rowCost at *; omega⟩⟩
      | moved a b left rank cursor rest less =>
        have decay : d.potential a b < q := by omega
        obtain ⟨u,t,tail,out⟩ := ih _ decay left rank (heap.framed fr) cursor.control (suffix.framed fr) rfl
        have scale := Nat.mul_le_mul_right (rowCost n) less
        rw [Nat.add_mul,Nat.one_mul,score] at scale
        have pay : (1+j+2)+d.potential a b*rowCost n ≤ q*rowCost n := by unfold rowCost at *; omega
        exact ⟨u,_,Steps.whileMore go top width body tail,rest.symm ▸ out.prepend nav pay⟩
    · have eq : i=d.lefts.length := by omega
      obtain ⟨u,t,path,b,fr,ready⟩ := checked_suffix heap (eq ▸ cur) suffix env values target
      exact ⟨u,t,path,Or.inr ⟨fr.mono (Finset.union_subset_union (scan_subset _) (Finset.Subset.refl _)),
        eq.symm ▸ finished_rows d k,ready,by omega⟩⟩

end LinftySVP.Layered.Main.Impl.Terminal.Seek.GroupView
