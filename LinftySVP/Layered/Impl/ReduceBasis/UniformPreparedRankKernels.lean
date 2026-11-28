import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedHeightCaller
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedFilterV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedInsertListV3
import LinftySVP.Layered.Impl.ReduceBasis.UniformVEnumIn

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
open Algorithm Structured Kit ArrayKernel C5 MV

theorem rankRoom {p m d : ℕ} (high : 257<p) (pos : 0<d) :
    let T := Rank.limit p m d
    257≤T ∧ m≤T ∧ 2*d≤T ∧ Rank.savedAt p m d≤T ∧ 2*2^d≤T := by
  intro T
  have store : p+2*m*d+2*2^d*d≤T := (Rank.work_le_limit ..)
  have p2 : 0<(2:ℕ)^d := by positivity
  have dm := Nat.mul_le_mul_right d (by omega : 2≤2*2^d)
  have mm : m≤2*m*d := by calc
    m ≤ 2*m := by omega
    _ ≤ _ := Nat.le_mul_of_pos_right _ pos
  have slots : 2*2^d≤2*2^d*d := Nat.le_mul_of_pos_right _ pos
  change 257≤T ∧ m≤T ∧ 2*d≤T ∧ p+2*m*d≤T ∧ 2*2^d≤T
  omega

/-- The filter on the actual next rank borrows the full original pitch and
fits the unmodified parent top. Its intrinsic allowance does not mention p. -/
theorem filterAtRank {m d p r : ℕ} (B : Mat m d) (more : r<d) (high : 257<p) (ops pk : ℕ) :
    let C := Rank.subbasis B (r+1) more
    let V := (Rank.prefixResult B r more.le).out
    let L := (C5.representatives C V).out
    let cp := Layer.scratch (Rank.workAt p m d) m (r+1) (2^(r+1))
    let a := cp+L.length*(r+1)
    let T := Rank.limit p m d
    let ans := C5.filterFacets C L
    FragmentIn Filter.body (Filter.writeArea a (r+1) (2*L.length))
      (fun v => Filter.Source C L p (2*d) cp a v ∧ v arena.val=(a:ℤ) ∧ Ledger v ops pk)
      (fun u => ∃ start : ℕ, a ≤ start ∧ start+ans.out.length*(r+1)≤Filter.endAt a (r+1) (2*L.length) ∧
        u Enum.output.val=(start:ℤ) ∧ u Enum.length.val=(ans.out.length:ℤ) ∧ Packed u start ans.out ∧
        Ledger u (ops+ans.localOps) (max pk ans.peak))
      ⟨filterSteps C L ops pk,T,filterWords C L ops pk+addressBits T⟩ := by
  intro C V L cp a T ans
  obtain ⟨_,hm,pitch,_,_⟩ := rankRoom (m:=m) high (by omega : 0<d)
  exact filterV3 C L ops pk hm (by omega) pitch (Rank.heap_bounds more (Rank.representatives_size C V)).2

/-- Recover the old enum's same-run frame and explicit count at one
caller-supported window. This consumes the original EnumUniform unchanged.
Only the window existence of the restricted actual call is external. -/
theorem enumAtPitchOfRuns {m r : ℕ} (enum : UniformPreparedChild.EnumUniform) (B : Mat m r) (t : Point m)
    (V : List (Coeff r)) (outer p tp vp zp ops pk T X : ℕ)
    (layout : Walk.Arrangement B V p (2*outer) tp vp zp (zp+r))
    (runs : ∀ w : Window, T≤w.hi → X≤(w.env 0).width → ∀ u,
      UniformVEnumIn.enumPre B t V p (2*outer) tp vp zp ops pk u → ∃ v k, Steps w Enum.body u v k) :
    ∃ D, FragmentIn Enum.body D (UniformVEnumIn.enumPre B t V p (2*outer) tp vp zp ops pk) (fun _ => True)
      ⟨UniformVEnumIn.enumSteps B t V p (2*outer) tp vp zp ops pk,T,X⟩ := by
  obtain ⟨D,kernel⟩ := enum B t V p (2*outer) tp vp zp ops pk layout
  exact ⟨D,UniformVEnumIn.ofRuns kernel runs⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared
