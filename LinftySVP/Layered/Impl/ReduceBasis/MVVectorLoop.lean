import LinftySVP.Layered.Impl.ReduceBasis.MVMetricRows

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

def words (p n : ℕ) := Finset.Ico p (p+n)
def vecTemps := locals 120
def vecBodyTemps := (vecTemps.erase 116).erase 117

/-- A heap write above the register bank leaves every unlisted register untouched. -/
theorem registersOutside {regs heap : Finset ℕ} {a b : Memory} (fr : SameOutside (regs ∪ heap) a b)
    (high : ∀ j ∈ heap, 256 ≤ j) (r : R) (free : r.val ∉ regs) : b r.val = a r.val :=
  fr _ (Finset.notMem_union.mpr ⟨free, fun h => Nat.not_le_of_lt r.isLt (high _ h)⟩)

theorem registersBelow {regs : Finset ℕ} {lo hi : ℕ} {a b : Memory}
    (fr : SameOutside (regs ∪ Finset.Ico lo hi) a b) (high : 256 ≤ lo) (r : R) (free : r.val ∉ regs) : b r.val = a r.val :=
  registersOutside fr (fun _ h => high.trans (Finset.mem_Ico.mp h).1) r free

theorem setZ_path (dst i src : R) (v : Memory) (p j : ℕ) (z : ℤ)
    (addrVal : v dst.val=(p : ℤ)) (index : v i.val=(j : ℤ)) (arg : v src.val=z)
    (no : src.val≠48) :
    ∃ u, Physical (setZ dst i src) v u ∧ SameOutside {48,p+j} v u ∧ u (p+j)=z := by
  let os : Ops := [.add addr dst i,.store addr src]
  have loc : ((p : ℤ)+j).toNat=p+j := by omega
  have touch : writesIn {48,p+j} os v := by
    simp [os,addr,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,Finsupp.update_apply,addrVal,index,loc]
  exact ⟨_,Physical.blockRun os v (by simp [os,Named.Op.lower]),evalBlock_frame touch,by
    simp [os,addr,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,addrVal,index,arg,loc,no]⟩

/-- The unwritten suffix retains its original words at every iteration.
A body may read the coordinate about to be replaced. -/
theorem vectorLoopAt {d} (len : R) (lenFree : 116 ≠ len.val) (dst : ℕ) (high : 257<dst) (data : Coeff d) (body : Text) (v : Memory)
    (rankV : v len.val=(d : ℤ)) (lit : Literals v)
    (cell : ∀ i : Fin d, ∀ a : Memory, SameOutside (vecTemps ∪ words dst i.val) v a →
      a 116=(i.val : ℤ) → ∃ b, Physical body a b ∧ SameOutside (insert (dst+i.val) vecBodyTemps) a b ∧ b (dst+i.val)=data i) :
    ∃ u, Physical (times 116 117 len body) v u ∧ SameOutside (vecTemps ∪ words dst d) v u ∧
      ∀ i : Fin d, u (dst+i.val)=data i := by
  let Inv (k : ℕ) (a : Memory) := SameOutside (vecTemps ∪ words dst k) v a ∧ ∀ i : Fin d, i.val<k → a (dst+i.val)=data i
  let W := vecBodyTemps ∪ words dst d
  have ctr : cursors 116 117⊆vecTemps := by decide
  have stable (k : ℕ) {a b : Memory} (fr : SameOutside (cursors 116 117) a b) (h : Inv k a) : Inv k b :=
    ⟨h.1.trans (fr.mono (ctr.trans Finset.subset_union_left)),fun i bound =>
      (fr _ (by simp [cursors,show ctl=256 from rfl]; omega)).trans (h.2 i bound)⟩
  have step (i : Fin d) (a : Memory) (h : Inv i.val a) (ix : a 116=(i.val : ℤ))
      (_ : a 117=((d-i.val : ℕ) : ℤ)) (_ : a 45=1) : ∃ b, Physical body a b ∧ SameOutside W a b ∧ Inv (i.val+1) b := by
    obtain ⟨b,st,fr,q⟩ := cell i a h.1 ix
    have tmp : vecBodyTemps ⊆ vecTemps := (Finset.erase_subset ..).trans (Finset.erase_subset ..)
    have nextWord : dst+i.val ∈ words dst (i.val+1) := by simp [words]
    have writeSet : insert (dst+i.val) vecBodyTemps ⊆ W :=
      Finset.insert_subset (Finset.mem_union_right _ (by simp [words,i.isLt])) Finset.subset_union_left
    have old := Finset.union_subset_union (Finset.Subset.refl vecTemps)
      (Finset.Ico_subset_Ico (a₁ := dst) le_rfl (by omega : dst+i.val ≤ dst+(i.val+1)))
    have newW := Finset.insert_subset (Finset.mem_union_right vecTemps nextWord) (tmp.trans Finset.subset_union_left)
    refine ⟨b,st,fr.mono writeSet,(h.1.mono old).trans (fr.mono newW),?_⟩
    intro j hj
    by_cases eq : j=i
    · subst j; exact q
    · have ne : j.val≠i.val := fun e => eq (Fin.ext e)
      have free : dst+j.val∉vecBodyTemps := fun x => outside_data (n := 120) (by decide) (by omega) (tmp x)
      exact (fr _ (by simp [ne,free])).trans (h.2 j (by omega))
  have init : Inv 0 v := ⟨SameOutside.refl _ _,by simp⟩
  have free (x : ℕ) (lo : x=116 ∨ x=117 ∨ x=45) : x∉W := by
    rcases lo with rfl|rfl|rfl <;> simp [W,vecBodyTemps,vecTemps,locals,words,show ctl=256 from rfl] <;> omega
  obtain ⟨u,run,_,endState⟩ := times_path 116 117 len body d Inv W (by decide) lenFree (by decide) (by decide)
    (free 116 (by simp)) (free 117 (by simp)) (free 45 (by simp)) stable step v init rankV lit.1 lit.2.1
  exact ⟨u,run,endState.1,fun i => endState.2 i i.isLt⟩

theorem vectorLoop {d} (dst : ℕ) (high : 257<dst) (data : Coeff d) (body : Text) (v : Memory)
    (rankV : v rank.val=(d : ℤ)) (lit : Literals v)
    (cell : ∀ i : Fin d, ∀ a : Memory, SameOutside (vecTemps ∪ words dst i.val) v a →
      a 116=(i.val : ℤ) → ∃ b, Physical body a b ∧ SameOutside (insert (dst+i.val) vecBodyTemps) a b ∧ b (dst+i.val)=data i) :
    ∃ u, Physical (times 116 117 rank body) v u ∧ SameOutside (vecTemps ∪ words dst d) v u ∧
      ∀ i : Fin d, u (dst+i.val)=data i :=
  vectorLoopAt rank (by decide) dst high data body v rankV lit cell

/-- A source coordinate is safe if it is outside the already written prefix.
This covers disjoint inputs and the current coordinate of an in-place vector. -/
theorem source_digit {d a b p dst k} {z : Coeff d} (h : CoeffAt a p z)
    (fr : SameOutside (vecTemps ∪ words dst k) a b) (i : Fin d) (safe : p≠0 → p+i.val∉words dst k) :
    (if p=0 then 0 else b (p+i.val))=z i := by
  rcases h with ⟨rfl,rfl⟩|⟨hi,val⟩
  · simp
  · have ne : p≠0 := by omega
    rw [if_neg ne]
    apply (fr _ ?_).trans (val i)
    simp [outside_data (n := 120) (by decide) (show 257<p+i.val by omega),vecTemps,safe ne]

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
