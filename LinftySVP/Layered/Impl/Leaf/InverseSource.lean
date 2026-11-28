import LinftySVP.Layered.Impl.Leaf.Wire
import LinftySVP.Layered.Impl.Leaf.Inverse
import LinftySVP.Layered.Impl.Prime.Read

/-! Clear denominators from the reduced basis at the actual leaf wire
address. The packet can represent a singular matrix. -/

namespace LinftySVP.Layered.Main.Impl.Leaf.InverseSource

open Algorithm Structured Model Kit ReduceBasis Prime.Prepare
open private Scan Scan.mk Scan.den scanCells scanPair scan_loop from LinftySVP.Layered.Impl.Prime.Read

private def readStart : Ops :=
  [.const 3 1,.const 4 2,.const 5 0,.add 6 27 5,.add 65 110 5,
    .mul 69 6 6,.const 66 1,.const 7 1]

def code : Text := .seq (block readStart) (.whilePos 69 scanPair)
def writes : Finset ℕ := scanCells ∪ {3,4,5,6,7,65,66,69}

private theorem pair_bound (q : ℚ) {B : ℕ} (width : Rational.Width q B) : pairCost q ≤ 4*B+3 := by
  have n : q.num.natAbs.size ≤ B := width.num
  have d : q.den.size ≤ B := width.den
  unfold pairCost
  omega

private theorem count_bound {B : ℕ} (xs : List ℚ) (width : ∀ q ∈ xs, Rational.Width q B) :
    scanCost xs ≤ xs.length*(4*B+3) := by
  induction xs with
  | nil => simp [scanCost]
  | cons q qs ih =>
    have qW := pair_bound q (width q (by simp))
    have tail := ih (fun x hx => width x (by simp [hx]))
    simp only [scanCost,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

private theorem heap_bound {a : Input} {w : Window} (fit : stdWidth a ≤ w.width) :
    1+a.n*a.n*(4*payloadBits a+3) ≤ (w.env 0).width := by
  let X := a.n+a.S+payloadBits a+2
  have n : a.n ≤ X := by dsimp [X]; omega
  have dim : a.n*a.n ≤ X^2 := by rw [pow_two]; exact Nat.mul_le_mul n n
  have val : 4*payloadBits a+3 ≤ 7*X := by dsimp [X]; omega
  have aBound := Nat.mul_le_mul dim val
  have eq : X^2*(7*X) = 7*X^3 := by ring
  rw [eq] at aBound
  have power : X^3 ≤ X^6 := Nat.pow_le_pow_right (by (dsimp [X]; omega)) (by decide)
  have ba := Nat.one_le_pow 6 X (by omega)
  have big : 100*X^6 ≤ (w.env 0).width := by
    change _ ≤ w.width+addressBits (max w.hi 0)+2
    change 100*X^6 ≤ w.width at fit
    omega
  omega

private theorem words_basis {a : Input} {d : GridData a.n} {c : Vec a.n}
    (h : (Request.leaf (a := a) d c).widthOK) :
    ∀ q ∈ entries d.gamma.basis, Rational.Width q (payloadBits a) := by
  have flat : wordsB d.gamma.basis = (a.n : ℤ) :: pairs (entries d.gamma.basis) := by
    simp [wordsB,wordsV,entries,pairs,List.flatMap_def,List.map_flatten,
      List.flatten_flatten,List.map_ofFn,Function.comp_def]
  intro q hq
  have atWord (z : ℤ) (hz : z ∈ wordsQ q) : bits z ≤ payloadBits a := by
    have raw : z ∈ pairs (entries d.gamma.basis) := List.mem_flatMap.mpr ⟨q,hq,hz⟩
    have hB : z ∈ wordsB d.gamma.basis := flat ▸ List.mem_cons_of_mem _ raw
    exact h z (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ hB))))))
  exact ⟨atWord _ (by simp [wordsQ]),atWord _ (by simp [wordsQ])⟩

private theorem pack_read {m : Memory} {p : ℕ} {qs : List ℚ} {ell : ℚ}
    (words : Copy.Stored m p (pairs qs))
    (scale : Rational.Pair m (p+2*qs.length) ell) :
    readWordsAt m p (pairs qs ++ wordsQ ell) := by
  have len := pairs_length qs
  intro i hi
  by_cases h : i < (pairs qs).length
  · exact (words i h).trans (List.getElem_append_left h).symm
  · rw [List.getElem_append_right (by omega)]
    have s : i < 2*qs.length+2 := by simpa only [List.length_append,len,wordsQ,List.length_cons,List.length_nil] using hi
    have j : i-(pairs qs).length = 0 ∨ i-(pairs qs).length = 1 := by omega
    rcases j with j|j
    · have e : p+i=p+2*qs.length := by omega
      simpa [e,j,wordsQ] using scale.num
    · have e : p+i=p+2*qs.length+1 := by omega
      simpa [e,j,wordsQ] using scale.den

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "den_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) only [
    readStart,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Finset.mem_insert,
    Finset.mem_singleton,ite_true,ite_false,add_zero, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

private theorem start_path {w : Window} {m : Memory} {n p : ℕ}
    (size : m 27 = n) (src : m 110 = p) (lo : 257 < p) (room : p+2*(n*n)+2 ≤ w.hi) :
    let t := evalBlock readStart m
    Steps w (block readStart) m t 8 ∧ SameOutside {3,4,5,6,7,65,66,69} m t ∧
      t 3 = 1 ∧ t 4 = 2 ∧ t 5 = 0 ∧ t 65 = p ∧ t 69 = (n*n : ℕ) ∧ t 7 = 1 ∧ t 66 = 1 := by
  have top := Nat.le_mul_self n
  have w0 : bits (0 : ℤ) ≤ (w.env 0).width := Nat.zero_le _
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have w2 : bits (2 : ℤ) ≤ (w.env 0).width := address_word (by omega : 2 ≤ w.hi)
  have wn := address_word (w := w) (addr := n) (by omega)
  have wp := address_word (w := w) (addr := p) (by omega)
  refine ⟨Steps.block _ (by den_eval),evalBlock_frame (by den_eval),?_,?_,?_,?_,?_,?_,?_⟩ <;> den_eval

theorem path {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n} {m : Memory}
    (p : PacketData w (Request.leaf d c : Request a .leaf).payload m)
    (dim : m 27 = a.n) (ptr : m 110 = Wire.basis w a.n)
    (fits : stdWidth a ≤ w.width) (words : (Request.leaf d c : Request a .leaf).widthOK) :
    ∃ u k, Steps w code m u k ∧ k ≤ 11+43*(a.n*a.n)+5*scanCost (entries d.gamma.basis) ∧
      SameOutside writes m u ∧ u 66 = (denominator d.gamma.basis : ℕ) := by
  let qs := entries d.gamma.basis
  let base := Wire.basis w a.n
  have len : qs.length = a.n*a.n := entries_length _
  have packetEnd := p.room
  rw [Wire.size] at packetEnd
  have lo : 257 < base := by dsimp [base,Wire.basis]; have := w.above; omega
  have room : base+2*(a.n*a.n)+2 ≤ w.hi := by dsimp [base,Wire.basis]; omega
  have fields := Wire.fields p
  have input := pack_read fields.basis (by (rw [len]; exact fields.scale))
  obtain ⟨start,frame,one,two,zero,src,count,cost,den⟩ := start_path dim ptr lo room
  have read : readWordsAt (evalBlock readStart m) base (pairs qs++wordsQ d.ell) :=
    input.keep frame lo (by decide)
  have st : Scan base qs d.ell 1 1 (evalBlock readStart m) :=
    Scan.mk one two zero src (by rw [len]; exact count) cost den read
  have bw := count_bound qs (words_basis words)
  rw [len] at bw
  have fit : 1+scanCost qs ≤ (w.env 0).width :=
    (Nat.add_le_add_left bw 1).trans (heap_bound fits)
  obtain ⟨u,k,last,kb,keep,out⟩ := scan_loop (1+scanCost qs) base qs d.ell 1 1
    _ st lo (by rw [len]; exact room) (by decide) le_rfl fit
  have eq : (qs.map Rat.den).prod = denominator d.gamma.basis := by
    simp [qs,entries,denominator,List.map_flatten,List.map_ofFn,List.prod_flatten,
      List.prod_ofFn,Function.comp_def]
  refine ⟨u,8+k,start.seq last,?_,(frame.mono (by decide : {3,4,5,6,7,65,66,69} ⊆ writes)).trans
    (keep.mono Finset.subset_union_left),?_⟩
  · change k ≤ 43*qs.length+5*scanCost qs+3 at kb
    rw [len] at kb
    change _ ≤ 11+43*(a.n*a.n)+5*scanCost qs
    omega
  · simpa only [Nat.one_mul,eq] using Scan.den out

end LinftySVP.Layered.Main.Impl.Leaf.InverseSource
