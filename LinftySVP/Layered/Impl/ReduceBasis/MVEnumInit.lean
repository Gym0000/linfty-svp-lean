import LinftySVP.Layered.Impl.ReduceBasis.MVEnumFrame
import LinftySVP.Layered.Impl.ReduceBasis.MVSlotWrite

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Slots
open Algorithm Structured Kit C5 ArrayKernel

def tagCells (tb d n : ℕ) := (Finset.range n).image (atIndex tb d)
def clearRegs : Finset ℕ := {48,148,149,150,ctl}

theorem tag_mem {d n p} (i : Fin n) : atIndex p d i.val∈tagCells p d n :=
  Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,rfl⟩
theorem tag_sub (p d n : ℕ) : tagCells p d n⊆Enum.tableWords d n p := by
  intro k hk
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
  simpa [Enum.tableWords] using member p (⟨i,Finset.mem_range.mp hi⟩ : Fin n) (k := 0) (Nat.zero_le d)

theorem clear_path (p d n : ℕ) (v : Memory) (hp : 257<p) (tb : v table.val=(p : ℤ))
    (rk : v rank.val=(d : ℤ)) (num : v slots.val=(n : ℤ)) (lit : Literals v) :
    ∃ u, Physical clear v u ∧ SameOutside (clearRegs ∪ tagCells p d n) v u ∧
      Slots.At (Array.replicate n none : Table d) p u := by
  let R : Finset ℕ := {48,150}
  let W := R ∪ tagCells p d n
  let D := clearRegs ∪ tagCells p d n
  let I (j : ℕ) (a : Memory) := SameOutside D v a ∧ ∀ i : Fin n, i.val<j → a (atIndex p d i.val)=0
  have header (r : MV.R) (f : r.val∉clearRegs) : r.val∉D := by
    apply Finset.notMem_union.mpr; refine ⟨f,fun hit => ?_⟩
    have q := (Finset.mem_Ico.mp (tag_sub p d n hit)).1; have := r.isLt; omega
  have ctr : cursors 148 149⊆D := (show cursors 148 149⊆clearRegs by decide).trans Finset.subset_union_left
  have stable (k : ℕ) {a b : Memory} (f : SameOutside (cursors 148 149) a b) (h : I k a) : I k b :=
    ⟨h.1.trans (f.mono ctr),fun i hi =>
      (f _ (by simp [cursors,atIndex,show ctl=256 from rfl]; omega)).trans (h.2 i hi)⟩
  have step (j : Fin n) (a : Memory) (h : I j.val a) (ix : a 148=(j.val : ℤ))
      (_ : a 149=((n-j.val : ℕ) : ℤ)) (oneA : a 45=1) :
      ∃ b, Physical (seqs [entry 150 148,op (.store 150 zero)]) a b ∧ SameOutside W a b ∧ I (j.val+1) b := by
    obtain ⟨b,address,ab,ptr⟩ := entry_path p d j.val a 150 148 (by decide)
      ((h.1 _ (header table (by decide))).trans tb) ((h.1 _ (header rank (by decide))).trans rk) ix oneA
    let k := atIndex p d j.val
    let c := b.update k 0
    have z : b 44=0 := (ab 44 (by decide)).trans ((h.1 _ (header zero (by decide))).trans lit.1)
    change b 150=(k : ℤ) at ptr
    have set : Physical (op (.store 150 zero)) b c := by
      simpa [c,op,zero,Named.Op.lower,bank,Op.eval,ptr,z] using Physical.instruction (.store 150 zero) b (by simp [Named.Op.lower])
    have f : SameOutside W a c := (ab.mono Finset.subset_union_left).update (Finset.mem_union_right _ (tag_mem j)) 0
    refine ⟨c,address.seq (set.seq (Physical.skip _)),f,h.1.trans (f.mono (Finset.union_subset_union (by decide : R⊆clearRegs) (by rfl))),?_⟩
    intro i hi
    by_cases eq : i=j
    · subst i; simp [c,k]
    · have ne : i.val≠j.val := fun e => eq (Fin.ext e)
      have sep := interval_disjoint (p := p) (d := d) ne (Nat.zero_le d)
      have diff : atIndex p d i.val≠k := by intro e; simp [k,e,words] at sep
      simp [c,Finsupp.update_apply,diff]
      exact (ab _ (by simp [atIndex]; omega)).trans (h.2 i (by omega))
  have init : I 0 v := ⟨SameOutside.refl _ _,by simp⟩
  have quiet (r : MV.R) (f : r.val∉R) : r.val∉W := by
    apply Finset.notMem_union.mpr; refine ⟨f,fun hit => ?_⟩
    have q := (Finset.mem_Ico.mp (tag_sub p d n hit)).1; have := r.isLt; omega
  obtain ⟨u,exec,_,done⟩ := times_path 148 149 slots _ n I W (by decide) (by decide) (by decide) (by decide)
    (quiet 148 (by decide)) (quiet 149 (by decide)) (quiet 45 (by decide)) stable step v init num lit.1 lit.2.1
  refine ⟨u,exec,done.1,hp,?_⟩
  intro i
  have hi : i.val<n := by simpa using i.isLt
  simpa [State] using done.2 ⟨i.val,hi⟩ hi

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Slots
