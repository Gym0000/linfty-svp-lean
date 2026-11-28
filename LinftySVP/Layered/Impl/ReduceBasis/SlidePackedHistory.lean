import LinftySVP.Layered.Impl.ReduceBasis.SlideDurableQuery
import LinftySVP.Layered.Impl.ReduceBasis.SlidePort

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDurable
open Algorithm Structured Kit ArrayKernel C5 MV

def size (q : Query) := q.rank+2*q.rows*q.rank
def Packed (u : Memory) : List Query → ℕ → ℕ → Prop
  | [],_,_ => True
  | q::qs,rp,zp => Stored rp zp q u ∧ Packed u qs (rp+5) (zp+size q)

theorem used_cons (q : Query) (qs : List Query) : SlidePort.wordsUsed (q::qs)=size q+SlidePort.wordsUsed qs := rfl
theorem used_append (qs rest : List Query) : SlidePort.wordsUsed (qs++rest)=SlidePort.wordsUsed qs+SlidePort.wordsUsed rest := by
  simp [SlidePort.wordsUsed]

theorem append {u r z} (xs ys : List Query) (before : Packed u xs r z)
    (more : Packed u ys (r+5*xs.length) (z+SlidePort.wordsUsed xs)) : Packed u (xs++ys) r z := by
  induction xs generalizing r z with
  | nil => simpa [SlidePort.wordsUsed] using more
  | cons q xs ih =>
    apply And.intro before.1
    apply ih before.2
    have loc : r+5+5*xs.length=r+5*(q::xs).length := by simp [Nat.mul_add]; omega
    simpa only [loc,used_cons,Nat.add_assoc] using more

theorem atIndex {u r z} (qs : List Query) (packed : Packed u qs r z) (i : Fin qs.length) :
    MV.ConditionPort.readQuery u (r+5*i.val)=qs[i] := by
  induction qs generalizing r z with
  | nil => exact Fin.elim0 i
  | cons q qs ih =>
    cases i using Fin.cases with
    | zero => simpa using read packed.1
    | succ j =>
      change MV.ConditionPort.readQuery u (r+5*(j.val+1))=qs[j]
      simpa only [Fin.val_succ,List.getElem_cons_succ,Nat.mul_add,Nat.mul_one,
        show ∀ x : ℕ, r+5+x=r+(x+5) by intro; omega] using ih packed.2 j

theorem readAll {u r z} (qs : List Query) (packed : Packed u qs r z) :
    (List.range qs.length).map (fun i => MV.ConditionPort.readQuery u (r+5*i))=qs := by
  apply List.ext_getElem
  · simp
  · intro i _ hi; simpa using atIndex qs packed ⟨i,hi⟩

def words (rp zp : ℕ) (qs : List Query) := Finset.Ico rp (rp+5*qs.length) ∪ Finset.Ico zp (zp+SlidePort.wordsUsed qs)

theorem keep {u v r z qs W} (fr : SameOutside W u v) (safe : ∀ i∈words r z qs, i∉W) (h : Packed u qs r z) :
    Packed v qs r z := by
  induction qs generalizing r z with
  | nil => trivial
  | cons q qs ih =>
    have desc (i : ℕ) (lo : r ≤ i) (hi : i<r+5) : v i=u i :=
      fr i (safe i (Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨lo,by simp [Nat.mul_add]; omega⟩)))
    have dat (i : ℕ) (lo : z ≤ i) (hi : i<z+size q) : v i=u i :=
      fr i (safe i (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨lo,by rw [used_cons]; omega⟩)))
    obtain ⟨⟨⟨rows,rank,bp,zp,ops⟩,ans,bas⟩,old⟩ := h
    refine ⟨⟨⟨(desc _ (by omega) (by omega)).trans rows,(desc _ (by omega) (by omega)).trans rank,
      (desc _ (by omega) (by omega)).trans bp,(desc _ (by omega) (by omega)).trans zp,
      (desc _ (by omega) (by omega)).trans ops⟩,?_,?_⟩,?_⟩
    · intro i; exact (dat _ (by omega) (by have := i.isLt; dsimp [size]; omega)).trans (ans i)
    · intro i
      have ix := i.isLt
      have mult : 2*q.rows*q.rank=2*(q.rows*q.rank) := by ring
      exact (dat _ (by omega) (by dsimp [size]; omega)).trans (bas i)
    · apply ih (fun i hi => safe i ?_) old
      simp only [words,Finset.mem_union,Finset.mem_Ico,List.length_cons,Nat.mul_add,Nat.mul_one,used_cons] at hi ⊢
      omega

theorem appendReturned {u v r z qs W} (old : Packed u qs r z) (fr : SameOutside W u v)
    (miss : ∀ i∈words r z qs, i∉W) (q : Query) (newRecord : Stored (r+5*qs.length) (z+SlidePort.wordsUsed qs) q v) :
    Packed v (qs++[q]) r z := append qs [q] (keep fr miss old) ⟨newRecord,trivial⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideDurable
