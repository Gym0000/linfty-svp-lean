import LinftySVP.Layered.Impl.ReduceBasis.MVFilterBuffers
import LinftySVP.Layered.Impl.ReduceBasis.MVRank

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 9000

def copyStep := seqs [block [.mul aux 244 rank,.add 246 Enum.output aux,.add 247 facets aux],copyZ 247 246]
def copyBody := times 244 245 count copyStep
def copyRegs := cursors 244 245∪(vecTemps∪{49,246,247})

theorem copy_path {d src dst : ℕ} (L : List (Coeff d)) (m : Memory) (sh : 257< src) (dh : 257<dst)
    (apart : dst+L.length*d≤ src) (S : Packed m src L) (ptr : m Enum.output.val=(src : ℤ))
    (dest : m facets.val=(dst : ℤ)) (dim : m rank.val=(d : ℤ)) (total : m count.val=(L.length : ℤ)) (lit : Literals m) :
    ∃ u, Physical copyBody m u ∧ SameOutside (copyRegs∪words dst (L.length*d)) m u ∧ Packed u dst L := by
  let D := copyRegs∪words dst (L.length*d)
  let stRegs := vecTemps∪({49,246,247} : Finset ℕ)
  let W := stRegs∪words dst (L.length*d)
  let I (j : ℕ) (a : Memory) := Packed a dst (L.take j)
  have ctr : cursors 244 245⊆D := Finset.subset_union_left.trans Finset.subset_union_left
  have lower := (show copyRegs⊆Finset.Ico 10 257 by decide)
  have old {a : Memory} (fr : SameOutside D m a) (r : R) (no : r.val∉copyRegs) := fr r.val (by have := r.isLt; simp [D,words,no]; omega)
  have free (r : R) (no : r.val∉stRegs) : r.val∉W := by have := r.isLt; simp [W,words,no]; omega
  obtain ⟨u,run,frame,out⟩ := framedTimes 244 245 count copyStep L.length D W I
    (SameOutside.refl _ m) (fun j => Fin.elim0 j) total lit.1 lit.2.1
    (free := ⟨free 244 (by decide),free 245 (by decide),free 45 (by decide)⟩) (controls := ctr)
    (writes := Finset.union_subset_union (by decide : stRegs⊆copyRegs) (by rfl))
    (fun _ _ _ f xs => xs.keep f (by intro i hit; have := (Finset.mem_Ico.mp hit).1; simp [cursors,show ctl=256 from rfl]; omega))
    (fun j a prior state i => by
      change a 244=(j.val : ℤ) at i
      let os : Ops := [.mul aux 244 rank,.add 246 Enum.output aux,.add 247 facets aux]
      let b := evalBlock os a
      let T : Finset ℕ := {49,246,247}
      obtain ⟨one, ab⟩ := Physical.blockFrame os a T
      have pref : SameOutside D m b := prior.trans (ab.mono ((show T⊆copyRegs by decide).trans Finset.subset_union_left))
      have s : a 198=(src : ℤ) := (old prior Enum.output (by decide)).trans ptr
      have t : a 166=(dst : ℤ) := (old prior facets (by decide)).trans dest
      have r : a 161=(d : ℤ) := (old prior rank (by decide)).trans dim
      have loc : b 246=((src+j.val*d : ℕ) : ℤ) ∧ b 247=((dst+j.val*d : ℕ) : ℤ) := by
        simp [b,os,aux,rank,facets,Enum.output,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,i,s,t,r]
      have remain : Packed b src L := S.keep pref (by
        intro k hit; have lo := (Finset.mem_Ico.mp hit).1
        exact Finset.notMem_union.mpr ⟨fun x => by have u := (Finset.mem_Ico.mp (lower x)).2; omega,
          fun x => by have u := (Finset.mem_Ico.mp x).2; omega⟩)
      have boundary := Nat.mul_le_mul_right d (Nat.succ_le_of_lt j.isLt)
      rw [Nat.succ_mul] at boundary
      have lb : Literals b := ⟨(old pref 44 (by decide)).trans lit.1,(old pref 45 (by decide)).trans lit.2.1,(old pref 46 (by decide)).trans lit.2.2⟩
      obtain ⟨u,copy,bu,out⟩ := copyZ_path 247 246 (dst+j.val*d) (src+j.val*d) L[j] b (by omega) (by decide) (by decide)
        loc.2 loc.1 ((old pref rank (by decide)).trans dim) lb (remain j) (ReadableDuring.right (by omega))
      let small := stRegs∪words (dst+j.val*d) d
      have stepFrame : SameOutside small a u := (ab.mono ((show T⊆stRegs by decide).trans Finset.subset_union_left)).trans
        (bu.mono (Finset.union_subset_union (by decide : vecTemps⊆stRegs) (by rfl)))
      have cover : small⊆W := Finset.union_subset_union (by rfl) (by
        intro k hit; simp [words] at hit ⊢; omega)
      have earlier := state.keep stepFrame (by
        intro k hit; have a := Finset.mem_Ico.mp hit
        have len : (L.take j.val).length=j.val := by simp [Nat.min_eq_left (Nat.le_of_lt j.isLt)]
        rw [len] at a
        exact Finset.notMem_union.mpr ⟨fun x => by have u := (Finset.mem_Ico.mp ((show stRegs⊆Finset.Ico 10 257 by decide) x)).2; omega,
          fun x => by have u := (Finset.mem_Ico.mp x).1; omega⟩)
      refine ⟨_,one.seq (copy.seq (Physical.skip _)),stepFrame.mono cover,?_⟩
      change Packed _ _ (L.take (j.val+1))
      rw [List.take_succ_eq_append_getElem j.isLt]
      apply earlier.snoc
      simpa [Nat.min_eq_left (Nat.le_of_lt j.isLt)] using out)
  exact ⟨u,run,frame,by simpa [I] using out⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Rank
