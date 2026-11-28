import LinftySVP.Layered.Impl.ReduceBasis.MVCountedScanTime
import LinftySVP.Layered.Impl.ReduceBasis.MVLayerDone

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ScanCharge
open Algorithm Structured Kit ArrayKernel C5

structure Header (p d n : ℕ) (u : Memory) : Prop where
  base : u 186=(p : ℤ)
  rank : u 161=(d : ℤ)
  count : u 187=(n : ℤ)
  zero : u 44=0
  one : u 45=1

def headers : Finset ℕ := {44,45,161,186,187}
theorem Header.keep {p d n a b D} (h : Header p d n a) (fr : SameOutside D a b)
    (free : ∀ i∈headers,i∉D) : Header p d n b := by
  exact ⟨(fr _ (free _ (by decide))).trans h.base,(fr _ (free _ (by decide))).trans h.rank,
    (fr _ (free _ (by decide))).trans h.count,(fr _ (free _ (by decide))).trans h.zero,(fr _ (free _ (by decide))).trans h.one⟩

def clearItem : Text := seqs [Slots.entry 150 148,op (.store 150 zero)]

theorem clear_count (p d n : ℕ) (u : Memory) (hp : 257<p) (h : Header p d n u) :
    Executed.count Slots.clear u=5+9*n := by
  apply Executed.times_exact clearItem n 4 (Header p d n) ?_ (fun _ s => s.one) _ u h h.count h.zero
  · intro a b f hold; exact hold.keep f (by decide)
  · intro j a ha ix rem
    obtain ⟨b,addr,ab,loc⟩ := Slots.entry_path p d j.val a 150 148 (by decide) ha.base ha.rank ix ha.one
    let k := Slots.atIndex p d j.val
    have high : 257<k := by dsimp [k,Slots.atIndex]; omega
    have hb := ha.keep ab (by decide)
    change b 150=(k : ℤ) at loc
    let c := b.update k 0
    have wr : Physical (op (.store 150 zero)) b c := by
      simpa [c,op,zero,Named.Op.lower,bank,Op.eval,loc,hb.zero] using Physical.instruction (.store 150 zero) b (by simp [Named.Op.lower])
    have bc := SameOutside.update_singleton b k 0
    have hc := hb.keep bc (by intro i hi; simp [headers] at hi; simp; omega)
    have tail := wr.seq (Physical.skip c)
    refine ⟨c,addr.seq tail,?_,hc,(bc 148 (by simp; omega)).trans (ab _ (by decide)),
      (bc 149 (by simp; omega)).trans (ab _ (by decide))⟩
    change Executed.count (.seq _ (.seq _ .skip)) a=_
    rw [Executed.seq addr tail,Executed.seq wr (Physical.skip c),Executed.skip,
      Executed.atom _ b (by simp [Named.Op.lower])]
    change Executed.count (Layered.block _) a+_=4
    rw [Executed.block _ a (by simp [Named.Op.lower])]; rfl

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.ScanCharge
