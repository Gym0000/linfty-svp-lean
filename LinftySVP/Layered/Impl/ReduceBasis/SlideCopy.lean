import LinftySVP.Layered.Impl.ReduceBasis.SlideWorkspace

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideCopy
open Algorithm Structured Kit ArrayKernel MV SlideSteps

def ctr : Counter := ⟨1,18,19,by decide,by decide,by decide⟩
def ops : Ops := [.add 140 164 178,.load 141 140,.add 140 166 178,.store 140 141]
def code := ctr.code (block ops)
def area (dst n : ℕ) := SlideCount.scratch ctr ∪ {140,141} ∪ Finset.Ico dst (dst+n)
def fromSlots (n src dst : ℕ) : Text :=
  seqs [SlideWorkspace.get n 161,SlideWorkspace.get src 164,SlideWorkspace.get dst 166,code]

structure Input {n} (x : Fin n → ℤ) (src dst : ℕ) (m : Memory) : Prop where
  size : m 161=(n : ℤ)
  source : m 164=(src : ℤ)
  dest : m 166=(dst : ℤ)
  sourceHigh : 257<src
  destHigh : 257<dst
  forward : dst ≤ src ∨ src+n ≤ dst
  data : ∀ i, m (src+i.val)=x i

/-- Both the zero-length exit and every tick are paid in this same copy
execution. Forward-safe overlapping source and destination are allowed. -/
theorem paidCore {n} (x : Fin n → ℤ) (src dst : ℕ) :
    Paid code (area dst n) (Input x src dst) (fun v => ∀ i, v (dst+i.val)=x i) (5+10*n) := by
  let regs (u : Memory) := u 161=(n : ℤ) ∧ u 164=(src : ℤ) ∧ u 166=(dst : ℤ)
  let P (k : ℕ) (u : Memory) := regs u ∧ 257<src ∧ 257<dst ∧ (dst ≤ src ∨ src+n ≤ dst) ∧
    (∀ i : Fin n, k ≤ i.val → u (src+i.val)=x i) ∧ (∀ i : Fin n, i.val<k → u (dst+i.val)=x i)
  have sub : SlideCount.scratch ctr⊆area dst n := Finset.subset_union_left.trans Finset.subset_union_left
  have go := SlideCount.paid ctr n 4 _ (block ops) P sub (fun _ _ h => h.1.1) (by
    rintro k a b fr ⟨⟨len,ap,bp⟩,ha,hb,sep,l,r⟩
    refine ⟨⟨(fr 161 (by decide)).trans len,(fr 164 (by decide)).trans ap,(fr 166 (by decide)).trans bp⟩,ha,hb,sep,?_,?_⟩
    · intro i hi; exact (fr _ (by simp [SlideCount.scratch,ctr,Port.reg,show ctl=256 from rfl]; omega)).trans (l i hi)
    · intro i hi; exact (fr _ (by simp [SlideCount.scratch,ctr,Port.reg,show ctl=256 from rfl]; omega)).trans (r i hi))
    (by
      intro i
      let P' (m : Memory) := P i.val m ∧ SlideCount.head ctr n i.val m
      have source (m : Memory) (h : P' m) : m (src+i.val)=x i := h.1.2.2.2.2.1 i le_rfl
      have sloc : ((src : ℤ)+i.val).toNat=src+i.val := by omega
      have dloc : ((dst : ℤ)+i.val).toNat=dst+i.val := by omega
      refine Paid.block ?_ (by simp [ops,Named.Op.lower])
      apply Fragment.uniformBlock (det := by simp [ops,Named.Op.lower])
      · intro a b ha hb
        have ai : a 178=(i.val : ℤ) := ha.2.1
        have bi : b 178=(i.val : ℤ) := hb.2.1
        have an : src+i.val≠140 := by have := ha.1.2.1; omega
        simp [ops,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
          Finsupp.update_apply,ha.1.1.2.1,hb.1.1.2.1,ha.1.1.2.2,hb.1.1.2.2,ai,bi,sloc,dloc,an,source a ha,source b hb]
      · rintro a ⟨⟨⟨len,ap,bp⟩,ha,hb,sep,l,r⟩,head⟩
        have ix : a 178=(i.val : ℤ) := head.1
        let S : Finset ℕ := {140,141,dst+i.val}
        have fr : SameOutside S a (evalBlock ops a) := evalBlock_frame (by
          simp [ops,S,writesIn,Op.writeAddress,Op.eval,Named.Op.lower,bank,Finsupp.update_apply,bp,ix,dloc])
        have cut : S⊆area dst n := by
          intro z hit
          simp [S,area,SlideCount.scratch,ctr,Port.reg] at hit ⊢
          rcases hit with rfl|rfl|rfl <;> simp [i.isLt]
        refine ⟨fr.mono cut,⟨⟨(fr 161 (by simp [S]; omega)).trans len,(fr 164 (by simp [S]; omega)).trans ap,
          (fr 166 (by simp [S]; omega)).trans bp⟩,ha,hb,sep,?_,?_⟩,(fr 178 (by simp [S]; omega)).trans ix⟩
        · intro j bound; exact (fr _ (by simp [S]; have := j.isLt; omega)).trans (l j (by omega))
        · intro j bound
          by_cases eq : j=i
          · subst j
            have non : src+i.val≠140 := by omega
            simp [ops,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ix,ap,bp,sloc,dloc,non,l i le_rfl]
          · have ne : j.val≠i.val := fun e => eq (Fin.ext e)
            exact (fr _ (by simp [S,ne]; omega)).trans (r j (by omega)))
  apply go.widen
  · intro u h; exact ⟨⟨h.size,h.source,h.dest⟩,h.sourceHigh,h.destHigh,h.forward,fun i _ => h.data i,by simp⟩
  · intro u h i; exact h.2.2.2.2.2 i i.isLt
  · omega

theorem run {n} (x : Fin n → ℤ) (src dst : ℕ) :
    SlideSteps.Fragment code (area dst n) (Input x src dst) (fun v => ∀ i, v (dst+i.val)=x i) :=
  (paidCore x src dst).fragment

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideCopy
