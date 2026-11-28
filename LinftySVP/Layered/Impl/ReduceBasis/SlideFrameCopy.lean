import LinftySVP.Layered.Impl.ReduceBasis.SlideCopy
import LinftySVP.Layered.Impl.ReduceBasis.SlideLoad
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallPrefix

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFrameCopy
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
open SlideFrame (At)
open SlideInstall (Data Local)

def external (p n : ℕ) := Finset.Ico 10 257 ∪ Finset.Ico p (p+n)

theorem fromSlots {n} (x : Fin n → ℤ) (fp src dst nSlot srcSlot dstSlot : ℕ)
    (hf : 257<fp) (hs : 257<src) (hd : 257<dst) (sep : dst ≤ src ∨ src+n ≤ dst) :
    SlideSteps.Fragment (SlideCopy.fromSlots nSlot srcSlot dstSlot) (external dst n)
      (fun u => u 3=(fp : ℤ) ∧ u (fp+nSlot)=(n : ℤ) ∧ u (fp+srcSlot)=(src : ℤ) ∧
        u (fp+dstSlot)=(dst : ℤ) ∧ Data x src u) (Data x dst) := by
  let args : List SlideLoad.Arg := [⟨nSlot,161,n⟩,⟨srcSlot,164,src⟩,⟨dstSlot,166,dst⟩]
  let P (u : Memory) := u 3=(fp : ℤ) ∧ u (fp+nSlot)=(n : ℤ) ∧ u (fp+srcSlot)=(src : ℤ) ∧
    u (fp+dstSlot)=(dst : ℤ) ∧ Data x src u
  have sub : SlideLoad.writes args⊆Finset.Ico 10 257 := by
    intro i h; simp [args,SlideLoad.writes,SlideLoad.dests] at h ⊢; omega
  have body := SlideCopy.run x src dst
  have values : ∀ u, P u → SlideLoad.entry fp args u := by
    rintro u h; refine ⟨h.1,?_⟩
    intro a ha; simp only [args,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
  apply SlideLoad.continueWith args hf (by intro a ha; simp only [args,List.mem_cons,List.not_mem_nil,or_false] at ha; rcases ha with rfl|rfl|rfl <;> norm_num)
    (by simp [args]) (.seq SlideCopy.code .skip) (external dst n) (sub.trans Finset.subset_union_left) P _ values
  · intro a b fr h
    have bank := fr.mono sub
    refine ⟨(bank 3 (by decide)).trans h.1,(bank _ (by simp; omega)).trans h.2.1,(bank _ (by simp; omega)).trans h.2.2.1,
      (bank _ (by simp; omega)).trans h.2.2.2.1,fun i => (bank _ (by simp; omega)).trans (h.2.2.2.2 i)⟩
  · have area : SlideCopy.area dst n⊆external dst n := by
      intro i hi; simp [SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,Port.reg,external,show ctl=256 from rfl] at *; omega
    apply Fragment.seq (g := SlideSwitch.skip _ _)
    apply (SlideCount.retain body area (fun _ _ _ _ h => h)).weaken _ (fun _ => id)
    rintro u ⟨h,r⟩
    exact ⟨r _ (by simp [args] : (⟨nSlot,161,(n : ℤ)⟩ : SlideLoad.Arg)∈args),
      r _ (by simp [args] : (⟨srcSlot,164,(src : ℤ)⟩ : SlideLoad.Arg)∈args),
      r _ (by simp [args] : (⟨dstSlot,166,(dst : ℤ)⟩ : SlideLoad.Arg)∈args),hs,hd,sep,h.2.2.2.2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideFrameCopy
