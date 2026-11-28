import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedInsertionParts
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedRankKernels

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit C5 ArrayKernel MV MV.Rank
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

theorem rankCopyRun {d src dst : ℕ} (L : List (Coeff d)) (m : Memory) (sh : 257< src) (dh : 257<dst)
    (apart : dst+L.length*d≤ src) (S : Packed m src L) (ptr : m Enum.output.val=(src : ℤ))
    (dest : m facets.val=(dst : ℤ)) (dim : m rank.val=(d : ℤ)) (total : m count.val=(L.length : ℤ)) (lit : Literals m) (T X : ℕ) (endAt : src+L.length*d≤T)
    (aw : T.size≤X) (width : max (max 1 L.length.size) (UniformVEnumIn.coeffWords L)≤X) :
    ∀ w : Window, (⟨SlideMeasure.cost L.length (3+SlideMeasure.cost d 6),T,X⟩ : Budget).fits w →
      ∃ u k, Steps w copyBody m u k ∧ k≤SlideMeasure.cost L.length (3+SlideMeasure.cost d 6) := by
  intro win fit
  have cap : 257≤T := by omega
  let D := copyRegs∪words dst (L.length*d)
  let stRegs := vecTemps∪({49,246,247} : Finset ℕ)
  let W := stRegs∪words dst (L.length*d)
  let I (j : ℕ) (a : Memory) := SameOutside D m a ∧ Packed a dst (L.take j)
  have ctr : cursors 244 245⊆D := Finset.subset_union_left.trans Finset.subset_union_left
  have lower := (show copyRegs⊆Finset.Ico 10 257 by decide)
  have old {a : Memory} (fr : SameOutside D m a) (r : R) (no : r.val∉copyRegs) := fr r.val (by have := r.isLt; simp [D,words,no]; omega)
  have stable (j : ℕ) {a b : Memory} (f : SameOutside (cursors 244 245) a b) (h : I j a) : I j b :=
    ⟨h.1.trans (f.mono ctr),h.2.keep f (by intro i hit; have := (Finset.mem_Ico.mp hit).1; simp [cursors,show ctl=256 from rfl]; omega)⟩
  have visit (j : Fin L.length) : FragmentIn copyStep W
      (fun a => I j.val a ∧ a 244=(j.val:ℤ) ∧ a 245=((L.length-j.val:ℕ):ℤ) ∧ a 45=1)
      (I (j.val+1)) ⟨3+SlideMeasure.cost d 6,T,X⟩ := by
    rintro w fit' a ⟨h,i,_,_⟩
    have th := cap.trans fit'.1
    have fin := Nat.mul_le_mul_right d (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at fin
    have nW : j.val.size≤X := (Nat.size_le_size j.isLt.le).trans ((le_max_right ..).trans ((le_max_left ..).trans width))
    have addr (k : ℕ) (h : k≤T) : addressBits k≤(w.env 0).width := (Nat.size_le_size h).trans (aw.trans fit'.2)
    let os : Ops := [.mul aux 244 rank,.add 246 Enum.output aux,.add 247 facets aux]
    let b := evalBlock os a
    let F : Finset ℕ := {49,246,247}
    have ab := evalBlock_frame (ops := os) (m := a) (d := F) (by simp [os,F,aux,writesIn,Named.Op.lower,bank,Op.writeAddress])
    have pref : SameOutside D m b := h.1.trans (ab.mono ((show F⊆copyRegs by decide).trans Finset.subset_union_left))
    have s : a 198=(src : ℤ) := (old h.1 Enum.output (by decide)).trans ptr
    have t : a 166=(dst : ℤ) := (old h.1 facets (by decide)).trans dest
    have r : a 161=(d : ℤ) := (old h.1 rank (by decide)).trans dim
    have loc : b 246=((src+j.val*d : ℕ) : ℤ) ∧ b 247=((dst+j.val*d : ℕ) : ℤ) := by
      simp [b,os,aux,rank,facets,Enum.output,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,i,s,t,r]
    have remain : Packed b src L := S.keep pref (by
      intro k hit; have lo := (Finset.mem_Ico.mp hit).1
      exact Finset.notMem_union.mpr ⟨fun x => by have u := (Finset.mem_Ico.mp (lower x)).2; omega,
        fun x => by have u := (Finset.mem_Ico.mp x).2; omega⟩)
    have boundary := Nat.mul_le_mul_right d (Nat.succ_le_of_lt j.isLt)
    rw [Nat.succ_mul] at boundary
    have lb : Literals b := ⟨(old pref 44 (by decide)).trans lit.1,(old pref 45 (by decide)).trans lit.2.1,(old pref 46 (by decide)).trans lit.2.2⟩
    have mulW : bits ((j.val:ℤ)*d)≤(w.env 0).width := by
      rw [← Int.natCast_mul]; exact addr _ (by omega)
    have ok : safeBlock w os a := by
      simp [os,aux,rank,facets,Enum.output,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,memoryAddresses,operands,
        Op.eval,Finsupp.update_apply,i,s,t,r,mulW,show addressBits j.val≤_ from nW.trans fit'.2,
        addr d (by omega),addr src (by omega),addr dst (by omega)] <;> omega
    have dataW : ∀ k, bits (L[j] k)≤X := fun k => (SlideMemory.digit_le_width _ k).trans
      ((UniformVEnumIn.le_coeffWords (List.getElem_mem j.isLt)).trans ((le_max_right ..).trans width))
    obtain ⟨u,k,copy,fee,bu,out⟩ := copyIn 247 246 (dst+j.val*d) (src+j.val*d) T X L[j] (by omega) (by decide) (by decide)
      (Or.inr (Or.inr (by omega))) (Or.inr (by omega)) (by omega) aw dataW w fit' b
      ⟨loc.2,loc.1,(old pref rank (by decide)).trans dim,lb,remain j⟩
    let small := stRegs∪words (dst+j.val*d) d
    have stepFrame : SameOutside small a u := (ab.mono ((show F⊆stRegs by decide).trans Finset.subset_union_left)).trans
      (bu.mono (Finset.union_subset_union (by decide : vecTemps⊆stRegs) (by rfl)))
    have cover : small⊆W := Finset.union_subset_union (by rfl) (by
      intro k hit; simp [words] at hit ⊢; omega)
    have earlier := h.2.keep stepFrame (by
      intro k hit; have a := Finset.mem_Ico.mp hit
      have len : (L.take j.val).length=j.val := by simp [Nat.min_eq_left (Nat.le_of_lt j.isLt)]
      rw [len] at a
      exact Finset.notMem_union.mpr ⟨fun x => by have u := (Finset.mem_Ico.mp ((show stRegs⊆Finset.Ico 10 257 by decide) x)).2; omega,
        fun x => by have u := (Finset.mem_Ico.mp x).1; omega⟩)
    have sub : W⊆D := Finset.union_subset_union (by decide : stRegs⊆copyRegs) (by rfl)
    refine ⟨_,_,(Steps.block os ok).seq (copy.seq (Steps.skip _ _)),?_,stepFrame.mono cover,h.1.trans (stepFrame.mono (cover.trans sub)),?_⟩
    · change k≤SlideMeasure.cost d 6 at fee
      change 3+(k+0)≤3+SlideMeasure.cost d 6
      omega
    rw [List.take_succ_eq_append_getElem j.isLt]
    apply earlier.snoc
    simpa [Nat.min_eq_left (Nat.le_of_lt j.isLt)] using out
  have free (r : R) (no : r.val∉stRegs) : r.val∉W := by have := r.isLt; simp [W,words,no]; omega
  have loop := FragmentIn.times 244 245 count copyStep L.length _ T X I W (by decide) (by decide) (by decide) (by decide)
    (free 244 (by decide)) (free 245 (by decide)) (free 45 (by decide)) stable cap ((le_max_left ..).trans width) visit
  obtain ⟨u,k,go,fee,_⟩ := loop win fit m ⟨(⟨SameOutside.refl _ _,by intro i; exact Fin.elim0 i⟩),total,lit.1,lit.2.1⟩
  exact ⟨_,_,go,fee⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
