import LinftySVP.Layered.Impl.ReduceBasis.TopChildSeed
import LinftySVP.Layered.Impl.ReduceBasis.SlideAskFields

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top.Marshal
open Algorithm Structured Kit ArrayKernel MV SlideSteps

def Source (fp cp : ℕ) (xs : List (ℕ × ℕ)) (value : ℕ → ℤ) (u : Memory) :=
  u 3=(fp : ℤ) ∧ u 151=(cp : ℤ) ∧ ∀ f∈xs,u (fp+f.2)=value f.2

def Stored (cp : ℕ) (xs : List (ℕ × ℕ)) (value : ℕ → ℤ) (v : Memory) :=
  ∀ f∈xs,v (cp+f.1)=value f.2

def cells (cp : ℕ) (xs : List (ℕ × ℕ)) :=
  ({152,155} : Finset ℕ) ∪ (xs.map (fun x => cp+x.1)).toFinset

private theorem deposit (cp i : ℕ) (z : ℤ) :
    Fragment (SlideCalls.toChild i 152) {155,cp+i} (fun u => u 151=(cp : ℤ) ∧ u 152=z)
      (fun u => u (cp+i)=z) := by
  have ix : ((cp : ℤ)+i).toNat=cp+i := by omega
  apply Fragment.uniformBlock (det := by simp [SlideCalls.toChild,Named.Op.lower])
  · rintro a b ⟨ap,az⟩ ⟨bp,bz⟩
    simp [SlideCalls.toChild,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,
      memoryAddresses,operands,Finsupp.update_apply,ap,az,bp,bz,ix]
  · rintro u ⟨ptr,val⟩
    exact ⟨evalBlock_frame (by simp [SlideCalls.toChild,writesIn,Named.Op.lower,bank,Op.writeAddress,Op.eval,
      Finsupp.update_apply,ptr,ix]),by
      simp [SlideCalls.toChild,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,ptr,val,ix]⟩

private theorem one (fp cp i k : ℕ) (z : ℤ) (hf : 257<fp) :
    Fragment (SlideCalls.passField i k) {152,155,cp+i}
      (fun u => u 3=(fp : ℤ) ∧ u 151=(cp : ℤ) ∧ u (fp+k)=z) (fun v => v (cp+i)=z) := by
  let read := SlideWorkspace.getPath (i := k) (z := z) 152 hf
  have first := read.weaken (P' := fun u => u 3=(fp : ℤ) ∧ u 151=(cp : ℤ) ∧ u (fp+k)=z)
    (fun _ h => ⟨h.1,h.2.2⟩) (fun _ => id)
  apply (SlideCount.retain (S := fun u => u 151=(cp : ℤ) ∧ u 152=z) first
    (show ({155,152} : Finset ℕ) ⊆ {152,155,cp+i} by intro _ h; simp at *; tauto)
    (fun u v h fr out => ⟨(fr 151 (by decide)).trans h.2.1,out⟩)).seq
  exact SlideCount.retain (deposit cp i z) (by intro x h; simp at *; tauto) (fun _ _ _ _ h => h)

theorem fields (fp cp : ℕ) (xs : List (ℕ × ℕ)) (value : ℕ → ℤ)
    (hf : 257<fp) (room : fp+96 ≤ cp) (valid : ∀ f∈xs,f.2<96) (unique : (xs.map Prod.fst).Nodup) :
    Fragment (seqs (xs.map fun f => SlideCalls.passField f.1 f.2)) (cells cp xs)
      (Source fp cp xs value) (Stored cp xs value) := by
  induction xs with
  | nil => exact (SlideSwitch.skip _ _).weaken (fun _ h => h) (fun _ _ f => by simp)
  | cons f xs ih =>
    obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp unique
    let small : Finset ℕ := {152,155,cp+f.1}
    let P (u : Memory) := Source fp cp xs value u ∧ u (cp+f.1)=value f.2
    have first : Fragment (SlideCalls.passField f.1 f.2) (cells cp (f::xs))
        (Source fp cp (f::xs) value) P := by
      let r := (one fp cp f.1 f.2 (value f.2) hf).weaken (P' := Source fp cp (f::xs) value)
        (fun u h => ⟨h.1,h.2.1,h.2.2 f (by simp)⟩) (fun _ => id)
      apply SlideCount.retain r (by (intro i h; simp [small,cells] at *; tauto))
      intro a b h fr out
      refine ⟨⟨(fr _ (by simp [small]; omega)).trans h.1,(fr _ (by simp [small]; omega)).trans h.2.1,?_⟩,out⟩
      intro x hx
      have lx := valid x (by simp [hx])
      exact (fr _ (by simp [small]; omega)).trans (h.2.2 x (by simp [hx]))
    apply first.seq
    apply SlideCount.retain ((ih (fun x hx => valid x (by simp [hx])) uniq).weaken (P' := P)
      (fun _ h => h.1) (fun _ => id)) (by (intro i h; simp [cells] at *; tauto))
    intro a b ha fr stored x hx
    rcases List.mem_cons.mp hx with rfl|tail
    · apply (fr _ ?_).trans ha.2
      simp only [cells,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,List.mem_toFinset,List.mem_map]
      rintro ((eq|eq)|⟨y,hy,eq⟩)
      · omega
      · omega
      · apply fresh; exact List.mem_map.mpr ⟨y,hy,Nat.add_left_cancel eq⟩
    · exact stored x tail

/-- The exact bulk transfer used by childCall; each source is below the
child and all 15 destinations are distinct. -/
theorem headerTransfer (fp cp : ℕ) (value : ℕ → ℤ) (hf : 257<fp) (room : fp+96 ≤ cp) :
    Fragment (seqs (frameFields.map fun f => SlideCalls.passField f.1 f.2)) (cells cp frameFields)
      (Source fp cp frameFields value) (Stored cp frameFields value) := by
  apply fields fp cp _ _ hf room _ (by decide)
  intro x hx
  have chk : frameFields.all (fun f => decide (f.2<96)) := by decide
  exact of_decide_eq_true (List.all_eq_true.mp chk x hx)

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top.Marshal
