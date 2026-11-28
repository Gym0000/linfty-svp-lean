import LinftySVP.Layered.Impl.ReduceBasis.MVFilterVectors
import LinftySVP.Layered.Impl.ReduceBasis.MVKeyAndMarkDebitV2
import LinftySVP.Layered.Impl.ReduceBasis.MVVectorUpdate

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit ArrayKernel C5

private def directTemp (o : I) : Bool := match o with
  | .const x _ | .add x _ _ | .sub x _ _ | .mul x _ _ | .ediv x _ _ | .emod x _ _ | .load x _ => decide (x.val∈vecBodyTemps)
  | .store _ _ | .fairBit _ => false

/-- Straight register arithmetic and loads preceding the single coordinate
store must leave the loop counters, constants and destination pointer intact. -/
private def inTemps : Text → Bool
  | .skip => true
  | .atom o => directTemp o
  | .seq t u | .ifPos _ t u => inTemps t && inTemps u
  | .whilePos _ _ => false

private theorem temp_run (t : Text) (ok : inTemps t=true) (m : Memory) :
    ∃ v, Physical t m v ∧ SameOutside vecBodyTemps m v := by
  induction t generalizing m with
  | skip => exact ⟨m,Physical.skip _,SameOutside.refl _ _⟩
  | atom o =>
    cases o <;> simp only [inTemps,directTemp,decide_eq_true_eq,Bool.false_eq_true] at ok
    all_goals first | contradiction |
      (refine ⟨_,Physical.instruction _ _ (by simp [Named.Op.lower]),?_⟩
       simp only [Named.Op.lower,bank,Op.eval,Named.Allocation.address,Nat.zero_add]
       exact (SameOutside.refl vecBodyTemps m).update ok _)
  | seq a b ia ib =>
    obtain ⟨first,last⟩ : inTemps a=true ∧ inTemps b=true := by simpa only [inTemps,Bool.and_eq_true] using ok
    obtain ⟨v,go,fr⟩ := ia first m
    obtain ⟨u,run,uv⟩ := ib last v
    exact ⟨u,go.seq run,fr.trans uv⟩
  | ifPos r a b ia ib =>
    obtain ⟨first,last⟩ : inTemps a=true ∧ inTemps b=true := by simpa only [inTemps,Bool.and_eq_true] using ok
    by_cases on : 0 < m r.val
    · obtain ⟨v,go,fr⟩ := ia first m
      exact ⟨v,Physical.yes on go,fr⟩
    · obtain ⟨u,go,fr⟩ := ib last m
      exact ⟨_,Physical.no on go,fr.update (by decide) 1⟩
  | whilePos => contradiction

private theorem transform_count (before : List Text) (fee : ℕ) (ok : inTemps (seqs before)=true)
    (charge : SlideStraightCost.price (seqs before)=some fee) (dst src : R) (p d : ℕ) (m : Memory)
    (high : 257<p) (destHigh : 120≤dst.val) (srcSafe : src.val≠48)
    (base : m dst.val=(p : ℤ)) (dim : m rank.val=(d : ℤ)) (lit : Literals m) :
    Executed.count (times 116 117 rank (seqs (before++[setZ dst 116 src]))) m ≤ 5+(5+(fee+2))*d := by
  let P (_ : ℕ) (v : Memory) := v dst.val=(p : ℤ)
  let W := vecBodyTemps∪words p d
  have no (r : ℕ) (lo : r≤256) (tmp : r∉vecBodyTemps) : r∉W := by simp [W,tmp,words]; omega
  have quiet : dst.val∉vecBodyTemps := by
    have := dst.isLt; simp [vecBodyTemps,vecTemps,locals,show ctl=256 from rfl]; omega
  have stable (k : ℕ) {a b : Memory} (f : SameOutside (cursors 116 117) a b) (h : P k a) : P k b :=
    (f _ (by have := dst.isLt; simp [cursors,show ctl=256 from rfl]; omega)).trans h
  apply Executed.times_const (P := P) (D := W) (fee+2) (by decide) (by decide) (by decide) (by decide)
    (no 116 (by decide) (by decide)) (no 117 (by decide) (by decide)) (no 45 (by decide) (by decide))
    stable _ m base dim lit.1 lit.2.1
  intro j a h ix _ _
  obtain ⟨b,read,ab⟩ := temp_run (seqs before) ok a
  have budget := Executed.straight_bound read charge
  obtain ⟨c,write,bc,_⟩ := setZ_path dst 116 src b p j.val (b src.val) ((ab _ quiet).trans h) ((ab _ (by decide)).trans ix) rfl srcSafe
  have sub : ({48,p+j.val} : Finset ℕ)⊆W := by
    intro k hk; rcases Finset.mem_insert.mp hk with rfl|eq
    · exact Finset.mem_union_left _ (by decide)
    · obtain rfl := Finset.mem_singleton.mp eq; exact Finset.mem_union_right _ (by simp [words,j.isLt])
  have next := (ab.mono (show vecBodyTemps⊆W from Finset.subset_union_left)).trans (bc.mono sub)
  let fin := write.seq (Physical.skip _)
  refine ⟨c,Physical.append (xs := before) (ys := [setZ dst 116 src]) read fin,next,(next _ (no _ dst.isLt.le quiet)).trans h,?_⟩
  rw [Executed.append_single_count (xs := before) read write]
  have sc := Executed.straight_bound write (k := 2) rfl
  omega

theorem addZ_count (dst x y : R) {p d : ℕ} {a : Memory} (high : 257<p) (reg : 120≤dst.val)
    (loc : a dst.val=(p : ℤ)) (dim : a rank.val=(d : ℤ)) (lit : Literals a) :
    Executed.count (addZ dst x y) a ≤ 5+16*d :=
  transform_count [getZ 118 x 116,getZ 119 y 116,op (.add 118 118 119)] 9 rfl rfl dst 118 p d a high reg (by decide) loc dim lit

theorem subScaled_count (dst x scale : R) {p d : ℕ} {a : Memory} (high : 257<p) (reg : 120≤dst.val)
    (loc : a dst.val=(p : ℤ)) (dim : a rank.val=(d : ℤ)) (lit : Literals a) :
    Executed.count (subScaled dst x scale) a ≤ 5+17*d :=
  transform_count [getZ 118 dst 116,getZ 119 x 116,block [.mul 119 119 scale,.sub 118 118 119]] 10 rfl rfl
    dst 118 p d a high reg (by decide) loc dim lit

theorem Filter.negative_count {p d : ℕ} {a : Memory} (high : 257<p)
    (loc : a vec.val=(p : ℤ)) (dim : a rank.val=(d : ℤ)) (lit : Literals a) :
    Executed.count negative a ≤ 5+12*d :=
  transform_count [getZ 118 member 116,op (.sub 118 zero 118)] 5 rfl rfl vec 118 p d a high (by decide) (by decide) loc dim lit

theorem Filter.difference_count {p d : ℕ} {a : Memory} (high : 257<p)
    (loc : a diff.val=(p : ℤ)) (dim : a rank.val=(d : ℤ)) (lit : Literals a) :
    Executed.count difference a ≤ 5+17*d :=
  transform_count [getZ 118 member 116,getZ 119 vec 116,block [.add 118 118 118,.sub 118 118 119]] 10 rfl rfl
    diff 118 p d a high (by decide) (by decide) loc dim lit

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
