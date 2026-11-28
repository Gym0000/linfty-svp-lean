import LinftySVP.Layered.Impl.Merge.Coordinates
import LinftySVP.Layered.Impl.Merge.GCD

/-! Canonical difference words. The physical Euclidean remainder loop used
here is the same one used before the bounded retention sampler is entered. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.Difference
open Algorithm Structured Kit Model Coordinates
open Machine (Reg)

def g (x y : ℚ) := (minus x y).natAbs.gcd (common x y)

theorem canonical (x y : ℚ) : (x-y).num = minus x y/(g x y : ℤ) ∧ (x-y).den = common x y/g x y := by
  have d : common x y ≠ 0 := (common_pos x y).ne'
  change _ ∧ _ 
  rw [Rat.sub_def']
  change (mkRat (minus x y) (common x y)).num = _ ∧ (mkRat (minus x y) (common x y)).den = _
  simp only [← Rat.normalize_eq_mkRat d,Rat.num_normalize,Rat.den_normalize,g,Int.gcd,true_and]

abbrev emit : Ops := [.ediv 103 103 106,.ediv 105 105 106,.store 123 103,.add 123 123 13,
  .store 123 105,.add 123 123 13]
abbrev body := Machine.chain [block Machine.coordinate,Machine.gcd 106 103 105,block emit]
def scratch := Coordinates.cells ∪ (insert 106 GCD.scratch) ∪ {122,123,ctl}
def writes (p n : ℕ) := scratch ∪ cellRange p (2*n)

private def trace (x y : ℚ) (p : ℕ) : List Signed.Line :=
  [.div 103 103 106 (minus x y) (g x y),.div 105 105 106 (common x y) (g x y),
   .store 123 103 p (minus x y/(g x y:ℤ)),.add 123 123 13 p 1,
   .store 123 105 (p+1) ((common x y : ℤ)/(g x y : ℤ)),.add 123 123 13 (p+1 : ℕ) 1]

private theorem emit_pair {w : Window} {m : Memory} (x y : ℚ) (p B : ℕ)
    (num : m 103 = minus x y) (den : m 105 = (common x y : ℕ)) (divisor : m 106 = (g x y : ℕ))
    (dst : m 123 = p) (one : m 13 = 1) (high : 256 < p) (room : p+2 ≤ w.hi)
    (bx : Width x B) (by' : Width y B) (wide : 2*B+1 ≤ (w.env 0).width) :
    let z := evalBlock emit m
    Steps w (block emit) m z 6 ∧ SameOutside ({103,105,123,p,p+1} : Finset ℕ) m z ∧
      Key.Cell z p (x-y) ∧ z 123 = (p+2 : ℕ) := by
  obtain ⟨bn,_,bd⟩ := bounds x y bx by'
  have gcdW : addressBits (g x y) ≤ 2*B := (Nat.size_le_size (Nat.gcd_le_right _ (common_pos x y))).trans bd
  have denW : addressBits (common x y) ≤ 2*B := bd
  have outN : bits (minus x y/(g x y : ℤ)) ≤ 2*B+1 :=
    (Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)).trans bn
  have outD : bits ((common x y : ℤ)/(g x y : ℤ)) ≤ 2*B :=
    (Nat.size_le_size (Int.natAbs_ediv_le_natAbs ..)).trans bd
  have addr : addressBits p ≤ _ := Rank.address_word w (show p ≤ w.hi by omega)
  have next : bits ((p : ℤ)+1) ≤ (w.env 0).width :=
    by simpa only [Nat.cast_add,Nat.cast_one] using Rank.address_word w (show p+1 ≤ w.hi by omega)
  have wo : bits (1:ℤ) ≤ (w.env 0).width := Rank.address_word w (by omega : 1 ≤ w.hi)
  have ok : Signed.valid w {103,105,123,p,p+1} (trace x y p) m := by
    simp (disch := omega) [trace,Signed.valid,Signed.Line.allowed,Signed.Line.put,Signed.Line.dest,Signed.Line.value,
      Refines.Arithmetic.eval,Finsupp.update_apply,num,den,divisor,dst,one] <;>
      (repeat' apply And.intro) <;> first | assumption | omega | ((repeat' split) <;> first | omega | assumption)
  obtain ⟨safe,fr,mem⟩ := Signed.trace (by omega) ok
  change evalBlock emit m = _ at mem
  have N := (canonical x y).1
  have D := (canonical x y).2
  refine ⟨Steps.block _ safe,evalBlock_frame fr,?_,?_⟩ <;> rw [mem]
  · constructor <;> simp (disch := omega) [trace,Signed.replay,Signed.Line.put,Signed.Line.dest,Signed.Line.value,
      Refines.Arithmetic.eval,Finsupp.update_apply,N,D] <;> (repeat' split) <;> first | omega | rfl
  · simp (disch := omega) [trace,Signed.replay,Signed.Line.put,Signed.Line.dest,Signed.Line.value,
      Refines.Arithmetic.eval,Finsupp.update_apply] <;> (repeat' split) <;> first | omega | rfl

theorem step {w : Window} {m : Memory} (x y : ℚ) (B p q dest : ℕ)
    (cx : Key.Cell m p x) (cy : Key.Cell m q y) (xp : m 120 = p) (yp : m 121 = q) (out : m 123 = dest)
    (zero : m 12 = 0) (one : m 13 = 1) (hp : 256 < p) (hq : 256 < q) (pr : p+2 ≤ dest)
    (qr : q+2 ≤ dest) (room : dest+2 ≤ w.hi)
    (xx : Width x B) (yy : Width y B) (wide : 2*B+1 ≤ (w.env 0).width) :
    ∃ z k, Steps w body m z k ∧ k ≤ 29+24*B ∧
      SameOutside (Coordinates.cells ∪ insert 106 GCD.scratch ∪ {103,105,123,dest,dest+1}) m z ∧
      z 120 = (p+2 : ℕ) ∧ z 121 = (q+2 : ℕ) ∧ z 123 = (dest+2 : ℕ) ∧ Key.Cell z dest (x-y) := by
  let u := evalBlock Machine.coordinate m
  obtain ⟨h,fr,x',y',num,_,den⟩ := Coordinates.run x y p q B cx cy xp yp one hp hq
    (pr.trans (by omega)) (qr.trans (by omega)) xx yy wide
  obtain ⟨nw,_,dw⟩ := bounds x y xx yy
  obtain ⟨v,j,gcd,jc,fg,divisor⟩ := GCD.steps (w := w) 106 103 105 u (minus x y) (common x y)
    (by decide) (by decide) ((fr 12 (by decide)).trans zero) num den (by omega) (nw.trans wide) (dw.trans (by omega))
  have both := fr.mono (show Coordinates.cells ⊆ Coordinates.cells ∪ insert 106 GCD.scratch from Finset.subset_union_left)
  have kept := both.trans (fg.mono Finset.subset_union_right)
  obtain ⟨emit,ef,cell,next⟩ := emit_pair x y dest B ((fg 103 (by decide)).trans num) ((fg 105 (by decide)).trans den)
    divisor ((kept 123 (by decide)).trans out) ((kept 13 (by decide)).trans one) (by omega) room xx yy wide
  refine ⟨_,_,h.seq (gcd.seq (emit.seq (Steps.skip w _))),by omega,
    (kept.mono Finset.subset_union_left).trans (ef.mono Finset.subset_union_right),
    (ef 120 (by simp; omega)).trans ((fg 120 (by decide)).trans x'),
    (ef 121 (by simp; omega)).trans ((fg 121 (by decide)).trans y'),next,cell⟩

end LinftySVP.Layered.Main.Impl.Merge.Difference
