import LinftySVP.Layered.Impl.Leaf.Model
import LinftySVP.Layered.Impl.ReduceBasis.Normalize

/-! Convert one little-endian proposal digit into its canonical rational
grid coordinate. The quotient is carried in register 45 for the next digit. -/

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Leaf.Proposal

open Algorithm Structured Model Kit
open ReduceBasis

private def digitOps : Ops :=
  [.emod 50 45 46, .sub 50 50 47, .mul 20 48 50,
   .const 51 0, .add 21 49 51, .ediv 45 45 46]

def code : Text := .seq (block digitOps) Normalize.code

private def digitWrites : Finset ℕ := {20,21,45,50,51}

def writes : Finset ℕ := digitWrites ∪ Normalize.writes

def coord (delta : ℚ) (b : ℤ) (radix rank : ℕ) : ℚ :=
  delta*((rank%radix : ℕ) - (b : ℚ))

structure DigitInput (m : Memory) (delta : ℚ) (b : ℤ) (radix rank : ℕ) : Prop where
  rankWord : m 45 = rank
  radixWord : m 46 = radix
  center : m 47 = b
  numerator : m 48 = delta.num
  denominator : m 49 = (delta.den : ℤ)

structure DigitWidths (delta : ℚ) (b : ℤ) (radix rank B : ℕ) : Prop where
  rankWord : addressBits rank ≤ B
  radixWord : addressBits radix ≤ B
  center : bits b ≤ B
  numerator : bits delta.num ≤ B
  denominator : bits (delta.den : ℤ) ≤ B

private theorem raw_eq (delta : ℚ) (b : ℤ) (radix rank : ℕ) :
    (↑(delta.num*((rank%radix : ℕ)-b)) : ℚ) / (delta.den : ℤ) = coord delta b radix rank := by
  rw [Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  calc
    (delta.num : ℚ)*((rank%radix : ℕ)-(b : ℚ))/(delta.den : ℚ) =
        ((delta.num : ℚ)/(delta.den : ℚ))*((rank%radix : ℕ)-(b : ℚ)) := by ring
    _ = coord delta b radix rank := by rw [Rat.num_div_den]; rfl

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "digit_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    digitOps,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Int.toNat_natCast,
    add_zero,ite_true,ite_false, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem digit_path {w : Window} {m : Memory} {delta : ℚ} {b : ℤ} {radix rank B : ℕ}
    (args : DigitInput m delta b radix rank) (words : DigitWidths delta b radix rank B)
    (room : 256 < w.hi) (Bpos : 0 < B) (hi : 3*B+1 ≤ (w.env 0).width) :
    let u := evalBlock digitOps m
    Steps w (block digitOps) m u digitOps.length ∧ SameOutside digitWrites m u ∧
      u 20 = delta.num*((rank%radix : ℕ)-b) ∧ u 21 = (delta.den : ℤ) ∧
      u 45 = (rank/radix : ℕ) ∧ bits (u 20) ≤ 3*B+1 := by
  obtain ⟨r,rad,c,num,den⟩ := args
  obtain ⟨rw,radw,bw,nw,dw⟩ := words
  change bits (rank : ℤ) ≤ B at rw
  change bits (radix : ℤ) ≤ B at radw
  have modEq : (rank : ℤ) % radix = ((rank%radix : ℕ) : ℤ) := (Int.natCast_emod ..).symm
  have divEq : (rank : ℤ) / radix = ((rank/radix : ℕ) : ℤ) := (Int.natCast_ediv ..).symm
  have modWidth : bits ((rank%radix : ℕ) : ℤ) ≤ B :=
    (Nat.size_le_size (Nat.mod_le ..)).trans rw
  have diffWidth := Random.bits_sub_le ((rank%radix : ℕ) : ℤ) b modWidth bw
  have prodWidth : bits (delta.num * ((rank%radix : ℕ)-b)) ≤ 3*B+1 :=
    (Random.bits_mul_le _ _).trans (by omega)
  have zero : bits 0 ≤ (w.env 0).width := Nat.zero_le _
  have frame : writesIn digitWrites digitOps m := by
    unfold digitWrites
    digit_eval
  have mem20 : evalBlock digitOps m 20 = delta.num*((rank%radix : ℕ)-b) := by digit_eval
  have mem21 : evalBlock digitOps m 21 = (delta.den : ℤ) := by digit_eval
  have mem45 : evalBlock digitOps m 45 = (rank/radix : ℕ) := by digit_eval
  exact ⟨Steps.block _ (by digit_eval),evalBlock_frame frame,mem20,mem21,mem45,mem20 ▸ prodWidth⟩

theorem digit_run {w : Window} {m : Memory} {delta : ℚ} {b : ℤ} {radix rank B : ℕ}
    (args : DigitInput m delta b radix rank) (word : DigitWidths delta b radix rank B)
    (room : 256 < w.hi) (Bpos : 0 < B) (hi : 3*B+1 ≤ (w.env 0).width) :
    let value := coord delta b radix rank
    ∃ u k, Steps w code m u k ∧ k ≤ 40+30*(3*B+1) ∧ SameOutside writes m u ∧
      u 10 = value.num ∧ u 11 = (value.den : ℤ) ∧ u 45 = (rank/radix : ℕ) := by
  obtain ⟨phys,frame,p,q,rank',pw⟩ := digit_path args word room Bpos hi
  have denWidth : bits (delta.den : ℤ) ≤ 3*B+1 := word.denominator.trans (by omega)
  obtain ⟨u,k,canon,kb,keep,num,den,_,_⟩ := Normalize.run _ _ p q (3*B+1) (p ▸ pw) denWidth
    (by omega) room hi
  rw [raw_eq] at num den
  refine ⟨u,digitOps.length+k,phys.seq canon,?_,
    (frame.mono Finset.subset_union_left).trans (keep.mono Finset.subset_union_right),
    num,den,(keep 45 (by decide)).trans rank'⟩
  change 6+k ≤ _
  omega

theorem digit_matches {n : ℕ} (d : GridData n) (rank : ℕ) (i : Fin n) :
    coord d.delta (halfSide d) (2*halfSide d).toNat
      (rank / ((2*halfSide d).toNat)^i.val) = offset d rank i := by
  simp only [coord,offset,digit,Int.cast_natCast]

end LinftySVP.Layered.Main.Impl.Leaf.Proposal
