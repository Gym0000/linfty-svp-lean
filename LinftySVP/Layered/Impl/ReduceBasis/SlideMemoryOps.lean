import LinftySVP.Layered.Impl.ReduceBasis.SlideMemoryFacts
import LinftySVP.Layered.Impl.ReduceBasis.SlideDescriptors
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallDense

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps
local notation "Bank" => SlideDescriptors.bank

@[simp] theorem safe_cons (D : Finset ℕ) (x : Slice) (xs : List Slice) :
    Safe D (x::xs) ↔ Parked D x ∧ Safe D xs := by
  simp [Safe]
@[simp] theorem safe_nil (D : Finset ℕ) : Safe D [] := by simp [Safe]
@[simp] theorem park_scalar (D : Finset ℕ) (p : ℕ) (z : ℤ) : Parked D (scalar p z) ↔ p∉D := by
  change (∀ i : Fin 1, p+i.val∉D) ↔ p∉D
  simp

theorem store (fp s n : ℕ) (r : R) (nr : r.val≠155) :
    Rule (SlideWorkspace.put s r) {155,fp+s} [reg 3 fp,reg r.val n] [field fp s n] := by
  apply Fragment.weaken (SlideWorkspace.putPath (fp := fp) (i := s) (z := (n : ℤ)) r nr)
  · simp [Known,reg]
  · simp [Known,field]

theorem loadField (fp s n : ℕ) (r : R) (hp : 257<fp) :
    Rule (SlideWorkspace.get s r) {155,r.val} [reg 3 fp,field fp s n] [reg r.val n] := by
  apply Fragment.weaken (SlideWorkspace.getPath (i := s) (z := (n : ℤ)) r hp)
  · simp [Known,reg,field]
  · simp [Known,reg]

def fieldWrites (fp i : ℕ) := insert (fp+i) Bank
def copyWrites (fp dst n : ℕ) := fieldWrites fp 48 ∪ Finset.Ico dst (dst+n)

private theorem twiceRegs (m d : ℕ) :
    Rule (block [.mul 152 152 153,.add 152 152 152]) {152}
      [reg 152 m,reg 153 d] [reg 152 (2*(m*d))] := by
  let os : Ops := [.mul 152 152 153,.add 152 152 152]
  apply Fragment.uniformBlock (os := os) (det := by simp [os,Named.Op.lower])
  · intro u v hu hv
    simp [Known,reg] at hu hv
    simp [os,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,hu.1,hu.2,hv.1,hv.2]
  · intro u h
    simp [Known,reg] at h ⊢
    refine ⟨evalBlock_frame (by simp [os,writesIn,Named.Op.lower,bank,Op.writeAddress]),?_⟩
    simp [os,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.1,h.2]; ring

theorem twoWords (fp i ms ds m d : ℕ) (hp : 257<fp) :
    Rule (SlideWorkspace.twoWords i ms ds) (fieldWrites fp i)
      [reg 3 fp,field fp ms m,field fp ds d] [field fp i (2*(m*d))] := by
  let E := fieldWrites fp i
  have sub {r : ℕ} (lo : 10 ≤ r) (hi : r<256) : ({155,r} : Finset ℕ)⊆E := by
    intro j h; simp [E,fieldWrites,SlideDescriptors.bank] at *; omega
  let start := use (loadField fp ms m 152 hp) [reg 3 fp,field fp ds d]
    (ctx := [reg 3 fp,field fp ms m,field fp ds d]) (by simp) (by simp)
    (by simp [reg,field]; omega) (sub (by decide) (by decide))
  let next := use (loadField fp ds d 153 hp) [reg 3 fp,reg 152 m]
    (ctx := [reg 152 m,reg 3 fp,field fp ds d]) (by simp) (by simp)
    (by simp [reg]) (sub (by decide) (by decide))
  let mul := use (E := E) (twiceRegs m d) [reg 3 fp] (ctx := [reg 153 d,reg 3 fp,reg 152 m])
    (by simp) (by simp) (by simp [reg]) (by simp [E,fieldWrites,SlideDescriptors.bank])
  let write := use (E := E) (store fp i (2*(m*d)) 152 (by decide)) []
    (ctx := [reg 152 (2*(m*d)), reg 3 fp]) (by simp) (by simp) (by simp)
    (by intro j hj; simp [E,fieldWrites,SlideDescriptors.bank] at *; omega)
  exact Fragment.seq start (Fragment.seq next (Fragment.seq mul (Fragment.seq write (SlideSwitch.skip _ _))))

theorem copyPlane {m d} (A : Mat m d) (fp ms ds ss ts src dst : ℕ) (hf : 257<fp) (hs : 257<src) (hd : 257<dst)
    (apart : src+2*(m*d) ≤ fp+48 ∨ fp+48<src) (si : ss≠48) (di : ts≠48)
    (sep : dst ≤ src ∨ src+2*(m*d) ≤ dst) :
    Rule (SlideMatrices.copyMat ms ds ss ts) (copyWrites fp dst (2*(m*d)))
      [reg 3 fp,field fp ms m,field fp ds d,field fp ss src,field fp ts dst,basis src A] [basis dst A] := by
  let n := 2*(m*d)
  let E := copyWrites fp dst n
  let keep := [reg 3 fp,field fp ss src,field fp ts dst,basis src A]
  have ready := use (twoWords fp 48 ms ds m d hf) keep
    (ctx := [reg 3 fp,field fp ms m,field fp ds d,field fp ss src,field fp ts dst,basis src A])
    (by simp) (by simp [keep]) (E := E) (by
      simp only [keep,safe_cons,safe_nil,and_true,field,reg,park_scalar]
      refine ⟨?_,?_,?_,?_⟩
      · simp [fieldWrites,SlideDescriptors.bank]
      · simp [fieldWrites,SlideDescriptors.bank,si]; omega
      · simp [fieldWrites,SlideDescriptors.bank,di]; omega
      · intro i
        change src+i.val∉fieldWrites fp 48
        have ix : i.val<2*(m*d) := i.isLt
        simp [fieldWrites,SlideDescriptors.bank]; omega) Finset.subset_union_left
  have sub : SlideFrameCopy.external dst n⊆E := by
    intro i hi; simp only [SlideFrameCopy.external,Finset.mem_union] at hi
    rcases hi with h|h
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
    · exact Finset.mem_union_right _ h
  have f := (SlideFrameCopy.fromSlots (SlideWire.word A) fp src dst 48 ss ts hf hs hd sep).weaken
    (P' := Known ([field fp 48 n]++keep)) (by
      simp only [keep,List.cons_append,List.nil_append,known_cons,known_nil,and_true,field,reg,scalar_holds]
      rintro u ⟨size,ptr,s,t,data⟩; exact ⟨ptr,size,s,t,data⟩)
    (Q' := Known [basis dst A]) (by simp [Known,basis,Slice.Holds])
  exact Fragment.seq ready (SlideCount.retain f sub (fun _ _ _ _ res => res))

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideMemory
