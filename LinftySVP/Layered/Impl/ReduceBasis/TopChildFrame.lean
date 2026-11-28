import LinftySVP.Layered.Impl.ReduceBasis.TopMarshal

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top.Marshal
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps

def headerArea (cp : ℕ) := ({3,151,152,155} : Finset ℕ) ∪ Finset.Ico cp (cp+96)
def startTexts := [SlideWorkspace.get SlideCalls.cursor 151,seqs (frameFields.map fun f => SlideCalls.passField f.1 f.2),
  SlideWorkspace.get SlideCalls.cursor 3]

def Ready (fp cp : ℕ) (values : ℕ → ℤ) (u : Memory) :=
  u 3=(fp : ℤ) ∧ u (fp+11)=(cp : ℤ) ∧ ∀ f∈frameFields,u (fp+f.2)=values f.2

private theorem before96 (f : ℕ × ℕ) (h : f∈frameFields) : f.1<96 ∧ f.2<96 := by
  have all : frameFields.all (fun f => decide (f.1<96 ∧ f.2<96)) := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all f h)

theorem start (fp cp : ℕ) (values : ℕ → ℤ) (hf : 257<fp) (separate : fp+96 ≤ cp) :
    Fragment (seqs startTexts) (headerArea cp) (Ready fp cp values)
      (fun v => v 3=(cp : ℤ) ∧ Stored cp frameFields values v) := by
  let D := headerArea cp
  let R (u : Memory) := Source fp cp frameFields values u ∧ u (fp+11)=(cp : ℤ)
  let P (u : Memory) := u 3=(fp : ℤ) ∧ u (fp+11)=(cp : ℤ) ∧ Stored cp frameFields values u
  have sub : cells cp frameFields ⊆ D := by
    intro i h
    simp only [cells,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,List.mem_toFinset,List.mem_map] at h
    rcases h with (rfl|rfl)|⟨f,mem,rfl⟩
    · simp [D,headerArea]
    · simp [D,headerArea]
    · apply Finset.mem_union_right; have := (before96 f mem).1; simp [Finset.mem_Ico]; omega
  have fromLow (i : ℕ) (hi : i<cp) (n1 : i≠152) (n2 : i≠155) : i∉cells cp frameFields := by
    simp only [cells,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,List.mem_toFinset,List.mem_map]
    rintro ((h|h)|⟨f,_,h⟩) <;> omega
  have load : Fragment (SlideWorkspace.get 11 151) D (Ready fp cp values) R := by
    let f := SlideWorkspace.getPath (i := 11) (z := (cp : ℤ)) 151 hf
    apply SlideCount.retain (f.weaken (P' := Ready fp cp values)
      (fun u h => ⟨h.1,h.2.1⟩) (fun _ => id)) (by intro i h; simp [D,headerArea] at *; tauto)
    intro u v h fr got
    refine ⟨⟨(fr _ (by decide)).trans h.1,got,fun f mem => ?_⟩,(fr _ (by simp; omega)).trans h.2.1⟩
    exact (fr _ (by simp; omega)).trans (h.2.2 f mem)
  have write : Fragment (seqs (frameFields.map fun f => SlideCalls.passField f.1 f.2)) D R P := by
    apply SlideCount.retain ((headerTransfer fp cp values hf separate).weaken (P' := R) (fun _ h => h.1) (fun _ => id)) sub
    intro u v h fr out
    exact ⟨(fr _ (fromLow _ (by omega) (by decide) (by decide))).trans h.1.1,
      (fr _ (fromLow _ (by omega) (by omega) (by omega))).trans h.2,out⟩
  let post (v : Memory) := v 3=(cp : ℤ) ∧ Stored cp frameFields values v
  have switchFP : Fragment (SlideWorkspace.get 11 3) D P post := by
    let f := SlideWorkspace.getPath (i := 11) (z := (cp : ℤ)) 3 hf
    apply SlideCount.retain (f.weaken (P' := P) (fun _ h => ⟨h.1,h.2.1⟩) (fun _ => id))
      (by intro i h; simp [D,headerArea] at *; tauto)
    intro u v h fr ptr
    exact ⟨ptr,fun f mem => (fr _ (by simp; omega)).trans (h.2.2 f mem)⟩
  exact load.seq (write.seq (switchFP.seq (SlideSwitch.skip D post)))

def Matches {m d} (cp : ℕ) (a : SlidePort.Args m d) (e : SlidePort.Entry) (values : ℕ → ℤ) :=
  ∀ f∈frameFields, SlidePort.fields cp a e f.1=some (values f.2)

theorem canonical {m d} (cp : ℕ) (a : SlidePort.Args m d) (e : SlidePort.Entry) (values : ℕ → ℤ)
    (agrees : Matches cp a e values) (v : Memory) (ptr : v 3=(cp : ℤ))
    (stored : Stored cp frameFields values v) : childFields cp a e v := by
  have atSlot (slot : ℕ) (hs : slot<12 ∨ (14 ≤ slot ∧ slot<17)) {z : ℤ}
      (read : SlidePort.fields cp a e slot=some z) : v (cp+slot)=z := by
    have existsSrc : ∃ src,(slot,src)∈frameFields := by
      rcases hs with h|⟨lo,h⟩ <;> interval_cases slot <;> first
        | exact ⟨_,List.Mem.head _⟩
        | (simp [frameFields])
    obtain ⟨src,atF⟩ := existsSrc
    exact (stored _ atF).trans (Option.some.inj ((agrees _ atF).symm.trans read))
  refine ⟨ptr,?_,?_⟩
  · intro i
    have hi : i.val < 12 := i.isLt
    exact atSlot _ (Or.inl hi) (by simp [SlidePort.fields,hi,List.getElem?_eq_getElem i.isLt])
  · intro i
    have hi : i.val < 3 := i.isLt
    change v (cp+14+i.val)=_
    rw [Nat.add_assoc]
    apply atSlot _ (Or.inr ⟨by omega,by omega⟩)
    simp [SlidePort.fields,show ¬14+i.val<12 by omega,List.getElem?_eq_getElem i.isLt]

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top.Marshal
