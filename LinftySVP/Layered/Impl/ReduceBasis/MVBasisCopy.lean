import LinftySVP.Layered.Impl.ReduceBasis.SlideCopyPaid
import LinftySVP.Layered.Impl.ReduceBasis.SlideWire

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.BasisCopy
open Algorithm Structured Kit ArrayKernel C5 SlideSteps
open SlideInstall (Data)
open SlideWire (word)

def setup : Ops := [.const 150 0,.add 252 161 150,.mul 161 160 162,.add 166 168 150]
def finish : Ops := [.const 150 0,.add 161 252 150,.add 164 166 150]
def code : Text := .seq (block setup) (.seq SlideCopy.code (block finish))
def cells (q n : ℕ) := Finset.Ico 10 257 ∪ Finset.Ico q (q+n)
def size (m d : ℕ) := 2*(m*d)

structure Input {m d} (B : Mat m d) (p q : ℕ) (u : Memory) : Prop where
  rows : u 160=(m : ℤ)
  rank : u 161=(d : ℤ)
  stride : u 162=((2*d : ℕ) : ℤ)
  src : u 164=(p : ℤ)
  dst : u 168=(q : ℤ)
  words : Data (word B) p u

structure Output {m d} (B : Mat m d) (q : ℕ) (v : Memory) : Prop where
  rows : v 160=(m : ℤ)
  rank : v 161=(d : ℤ)
  src : v 164=(q : ℤ)
  words : Data (word B) q v

private theorem setupRun {m d} (B : Mat m d) (p q : ℕ) (hp : 257<p) (hq : 257<q)
    (sep : q≤p ∨ p+size m d≤q) :
    Fragment (block setup) (cells q (size m d)) (Input B p q)
      (fun v => SlideCopy.Input (word B) p q v ∧ v 160=(m : ℤ) ∧ v 252=(d : ℤ)) := by
  apply Fragment.uniformBlock (det := by simp [setup,Named.Op.lower])
  · intro u v a b
    simp [setup,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,a.rank,b.rank,a.rows,b.rows,a.stride,b.stride,a.dst,b.dst]
  · intro u h
    let S : Finset ℕ := {150,161,166,252}
    have fr : SameOutside S u (evalBlock setup u) := evalBlock_frame (by
      simp [S,setup,writesIn,Named.Op.lower,bank,Op.writeAddress])
    have sub : S⊆cells q (size m d) := (by decide : S⊆Finset.Ico 10 257).trans Finset.subset_union_left
    refine ⟨fr.mono sub,⟨?_,(fr 164 (by decide)).trans h.src,?_,hp,hq,sep,
      fun i => (fr _ (by simp [S]; omega)).trans (h.words i)⟩,(fr 160 (by decide)).trans h.rows,?_⟩
    all_goals simp [setup,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,h.rows,h.rank,h.stride,h.dst] <;> ring

private theorem finishRun {m d} (B : Mat m d) (q : ℕ) (hq : 257<q) :
    Fragment (block finish) (cells q (size m d))
      (fun v => Data (word B) q v ∧ v 160=(m : ℤ) ∧ v 252=(d : ℤ) ∧ v 166=(q : ℤ)) (Output B q) := by
  apply Fragment.uniformBlock (det := by simp [finish,Named.Op.lower])
  · rintro u v ⟨_,_,d₀,q₀⟩ ⟨_,_,d₁,q₁⟩
    simp [finish,blockBudget,atomBudget,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,operands,
      Finsupp.update_apply,d₀,q₀,d₁,q₁]
  · rintro u ⟨data,row,dim,ptr⟩
    let S : Finset ℕ := {150,161,164}
    have fr : SameOutside S u (evalBlock finish u) := evalBlock_frame (by
      simp [S,finish,writesIn,Named.Op.lower,bank,Op.writeAddress])
    refine ⟨fr.mono ((by decide : S⊆Finset.Ico 10 257).trans Finset.subset_union_left),
      (fr 160 (by decide)).trans row,?_,?_,fun i => (fr _ (by simp [S]; omega)).trans (data i)⟩
    all_goals simp [finish,evalBlock,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,dim,ptr]

/-- Forward array copy from the rank seed registers. The row and rank are
restored and register 164 names the new, writable dense operand. -/
theorem paid {m d} (B : Mat m d) (p q : ℕ) (hp : 257<p) (hq : 257<q)
    (sep : q≤p ∨ p+size m d≤q) :
    Paid code (cells q (size m d)) (Input B p q) (Output B q) (12+10*(size m d)) := by
  let n := size m d
  let P (v : Memory) := SlideCopy.Input (word B) p q v ∧ v 160=(m : ℤ) ∧ v 252=(d : ℤ)
  let Q (v : Memory) := Data (word B) q v ∧ v 160=(m : ℤ) ∧ v 252=(d : ℤ) ∧ v 166=(q : ℤ)
  obtain ⟨b,run⟩ := SlideCopy.paid (word B) p q
  have mid : Paid SlideCopy.code (cells q n) P Q (SlideCopy.stepFee n) := by
    refine ⟨b,fun w fit u h => ?_⟩
    obtain ⟨v,j,st,bd,fr,out⟩ := run w fit u h.1
    have no (i : ℕ) (a : i=160 ∨ i=252 ∨ i=166) : i∉SlideCopy.area q n := by
      simp [SlideCopy.area,SlideCount.scratch,SlideCopy.ctr,Port.reg,show ctl=256 from rfl]; omega
    have sub : SlideCopy.area q n⊆cells q n := Finset.union_subset_union (by decide) (by rfl)
    exact ⟨v,j,st,bd,fr.mono sub,out,(fr _ (no _ (by simp))).trans h.2.1,
      (fr _ (no _ (by simp))).trans h.2.2,(fr _ (no _ (by simp))).trans h.1.dest⟩
  have a := Paid.block (setupRun B p q hp hq sep) (by simp [setup,Named.Op.lower])
  have z := Paid.block (finishRun B q hq) (by simp [finish,Named.Op.lower])
  exact (a.seq (mid.seq z)).widen (fun _ => id) (fun _ => id) (by simp [setup,finish,SlideCopy.stepFee,n]; omega)

theorem run {m d} (B : Mat m d) (p q : ℕ) (hp : 257<p) (hq : 257<q)
    (sep : q≤p ∨ p+size m d≤q) :
    Fragment code (cells q (size m d)) (Input B p q) (Output B q) := by
  obtain ⟨b,f⟩ := paid B p q hp hq sep
  exact ⟨{b with steps := 12+10*size m d},f⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.BasisCopy
