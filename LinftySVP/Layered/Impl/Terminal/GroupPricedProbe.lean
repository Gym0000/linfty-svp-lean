import LinftySVP.Layered.Impl.Terminal.GroupCountRaw
import LinftySVP.Layered.Impl.Terminal.BranchFrame

namespace LinftySVP.Layered.Main.Impl.Terminal.Directory.GroupCount.Priced
open Algorithm Structured Model Kit Termination Merge Search.Terminal
open private GroupCount.probe_path from LinftySVP.Layered.Impl.Terminal.GroupCountRaw

theorem probe_cell {w : Window} {r T l i c B : ℕ} {K : ℤ} {m : Memory} (s : Bank r T l i c K m)
    (x : Radix.Record) (stored : m (r+2*i)=x.key) (low : 257 < r) (size : r+2*i < w.hi)
    (key : bits x.key ≤ B) (old : bits K ≤ B) (wide : 2*(B+1) ≤ (w.env 0).width) :
    let v := evalBlock probe m
    Steps w (block probe) m v 5 ∧ SameOutside ({147,235}:Finset ℕ) m v ∧ (0 < v 147 ↔ x.key≠K) ∧ bits (v 147) ≤ (w.env 0).width := by
  let tr : List Signed.Line := [.mul 235 143 242 i 2,.add 235 146 235 r (i*2),.load 147 235 (r+2*i) x.key,
    .sub 147 147 142 x.key K,.mul 147 147 147 (x.key-K) (x.key-K)]
  have diff := Random.bits_sub_le _ _ key old
  have sq := Random.bits_mul_le (x.key-K) (x.key-K)
  have word (n : ℕ) (hi : n ≤ w.hi) : addressBits n ≤ (w.env 0).width := Rank.address_word w hi
  have iw := word i (by omega); have rw_ := word r (by omega)
  have pw : bits ((i : ℤ)*2) ≤ (w.env 0).width := by simpa using Rank.address_word w (show i*2 ≤ w.hi by omega)
  have two : bits (2 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 2 ≤ w.hi)
  have ok : Signed.valid w {147,235} tr m := by
    simp (disch := omega) [tr,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,
      Finsupp.update_apply,s.index,s.two,s.records,s.saved,stored,iw,rw_,pw,two,Nat.mul_comm i 2] <;> omega
  obtain ⟨safe,_,eqn⟩ := Signed.trace (by omega) ok
  change safeBlock w probe m at safe; change evalBlock probe m=_ at eqn
  have prior := GroupCount.probe_path s x stored low
  refine ⟨Steps.block _ safe,prior.2.1,prior.2.2,?_⟩
  rw [eqn]; simp [tr,Signed.replay,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,Finsupp.update_apply]; omega

private theorem id_read {w : Window} {r T l i c id : ℕ} {K : ℤ} {m : Memory} (s : Bank r T l i c K m)
    (store : m (r+2*i+1)=(id : ℤ)) (low : 257 < r) (read : r+2*i+1 < w.hi) (lhs : l ≤ w.hi) (fit : id ≤ w.hi) :
    let v := evalBlock identify m
    Steps w (block identify) m v 5 ∧ SameOutside ({148,149,235}:Finset ℕ) m v ∧ v 149=(l : ℤ)-id := by
  let tr : List Signed.Line := [.mul 235 143 242 i 2,.add 235 146 235 r (i*2),.add 235 235 241 (r+2*i) 1,
    .load 148 235 (r+2*i+1) id,.sub 149 150 148 l id]
  have word (n : ℕ) (hi : n ≤ w.hi) : addressBits n ≤ (w.env 0).width := Rank.address_word w hi
  have iw := word i (by omega); have rw_ := word r (by omega); have lw := word l lhs; have kw := word id fit
  have pw : bits ((i : ℤ)*2) ≤ (w.env 0).width := by simpa using Rank.address_word w (show i*2 ≤ w.hi by omega)
  have idx : bits ((r : ℤ)+i*2) ≤ (w.env 0).width := by simpa using Rank.address_word w (show r+i*2 ≤ w.hi by omega)
  have xp : bits ((r : ℤ)+2*i) ≤ (w.env 0).width := by rw [mul_comm 2]; exact idx
  have two : bits (2 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 2 ≤ w.hi)
  have one : bits (1 : ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have ok : Signed.valid w {148,149,235} tr m := by
    simp (disch := omega) [tr,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,
      Finsupp.update_apply,s.index,s.two,s.one,s.leftCount,s.records,store,iw,rw_,pw,one,two,lw,kw,xp,Nat.mul_comm i 2] <;> omega
  obtain ⟨safe,f,eqn⟩ := Signed.trace (by omega) ok
  change safeBlock w identify m at safe; change writesIn {148,149,235} identify m at f; change evalBlock identify m=_ at eqn
  refine ⟨Steps.block _ safe,evalBlock_frame f,?_⟩
  rw [eqn]; simp [tr,Signed.replay,Signed.Line.put,Signed.Line.dest,Signed.Line.value,Layered.Refines.Arithmetic.eval,Finsupp.update_apply]

end LinftySVP.Layered.Main.Impl.Terminal.Directory.GroupCount.Priced
