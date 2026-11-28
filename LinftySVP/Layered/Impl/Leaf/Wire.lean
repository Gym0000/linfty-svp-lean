import LinftySVP.Layered.Impl.Leaf.Start
import LinftySVP.Layered.Impl.Leaf.Copy
import LinftySVP.Layered.Impl.Prime.Input
import LinftySVP.Layered.Impl.ReduceBasis.Rational

/-! Wire addresses computed from the original leaf packet and its dimension. -/

namespace LinftySVP.Layered.Main.Impl.Leaf.Wire

open Algorithm Structured Model Kit ReduceBasis

def original (w : Window) := w.ptr+2
def basis (w : Window) (n : ℕ) := w.ptr+2*(n*n)+n+4
def scale (w : Window) (n : ℕ) := basis w n+2*(n*n)
def meshPtr (w : Window) (n : ℕ) := scale w n+2
def node (w : Window) (n : ℕ) := meshPtr w n+2

private theorem append_words {m : Memory} {p : ℕ} {xs ys : List ℤ}
    (h : Copy.Stored m p (xs++ys)) :
    Copy.Stored m p xs ∧ Copy.Stored m (p+xs.length) ys := by
  constructor
  · intro i hi
    have h' := h i (by simp only [List.length_append]; omega)
    rw [List.getElem_append_left hi] at h'
    exact h'
  · intro i hi
    have h' := h (xs.length+i) (by simp only [List.length_append]; omega)
    simpa only [List.getElem_append_right (by omega : xs.length ≤ xs.length+i),
      Nat.add_sub_cancel_left,Nat.add_assoc] using h'

private theorem stored_pair {m : Memory} {p : ℕ} {x : ℚ} (h : Copy.Stored m p (wordsQ x)) :
    Rational.Pair m p x := by
  exact ⟨by simpa [wordsQ] using h 0 (by simp [wordsQ]),h 1 (by simp [wordsQ])⟩

structure Fields (a : Input) (w : Window) (d : GridData a.n) (c : Vec a.n) (m : Memory) : Prop where
  original : Copy.Stored m (original w) (Prime.Prepare.pairs (entries a.B))
  basis : Copy.Stored m (basis w a.n) (Prime.Prepare.pairs (entries d.gamma.basis))
  scale : Rational.Pair m (scale w a.n) d.ell
  mesh : Rational.Pair m (meshPtr w a.n) d.delta
  node : Copy.Stored m (node w a.n) (wordsV c)

private theorem basis_pairs {n : ℕ} (A : RationalBasis n) :
    wordsB A = (n : ℤ) :: Prime.Prepare.pairs (entries A) := by
  simp [wordsB,wordsV,entries,Prime.Prepare.pairs,List.flatMap_def,List.map_flatten,
    List.flatten_flatten,List.map_ofFn,Function.comp_def]

theorem vector_size {n : ℕ} (v : Vec n) : (wordsV v).length = 2*n := by
  have h := listWords_length [v]
  simp only [listWords,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,
    List.length_nil,Nat.zero_add,Nat.mul_one] at h
  omega

theorem size (a : Input) (d : GridData a.n) (c : Vec a.n) :
    (Request.leaf (a := a) d c).payload.length = 4*(a.n*a.n)+3*a.n+7 := by
  simp only [Request.payload,gridWords,gammaWords,wordsQ,basis_pairs,List.length_append,List.length_cons,
    List.length_nil,List.length_ofFn,Prime.Prepare.pairs_length,Prime.Prepare.entries_length,vector_size]
  omega

private theorem payload_split (a : Input) (d : GridData a.n) (c : Vec a.n) :
    (Request.leaf (a := a) d c).payload =
      (a.n : ℤ) :: (Prime.Prepare.pairs (entries a.B) ++
        (((d.gamma.p : ℤ) :: (List.ofFn (fun i => (d.gamma.u i : ℤ)) ++ [(a.n : ℤ)])) ++
        (Prime.Prepare.pairs (entries d.gamma.basis) ++ (wordsQ d.ell ++ (wordsQ d.delta ++ wordsV c))))) := by
  simp only [Request.payload,gridWords,gammaWords,basis_pairs,List.cons_append,List.append_assoc,List.nil_append]

theorem fields {a : Input} {w : Window} {d : GridData a.n} {c : Vec a.n} {m : Memory}
    (p : PacketData w (Request.leaf (a := a) d c).payload m) : Fields a w d c m := by
  rw [payload_split] at p
  have all := Prime.Prepare.readWordsAt.cons (p := w.ptr+1) p.word
  let header : List ℤ := (d.gamma.p : ℤ) :: (List.ofFn (fun i => (d.gamma.u i : ℤ)) ++ [(a.n : ℤ)])
  obtain ⟨raw,rest⟩ := append_words (xs := Prime.Prepare.pairs (entries a.B)) all.2
  obtain ⟨_,rest⟩ := append_words (xs := header) rest
  obtain ⟨bs,rest⟩ := append_words (xs := Prime.Prepare.pairs (entries d.gamma.basis)) rest
  obtain ⟨es,rest⟩ := append_words (xs := wordsQ d.ell) rest
  obtain ⟨ds,cs⟩ := append_words (xs := wordsQ d.delta) rest
  have tailLen (A : RationalBasis a.n) :
      (Prime.Prepare.pairs (entries A)).length = 2*(a.n*a.n) := by
    rw [Prime.Prepare.pairs_length,Prime.Prepare.entries_length]
  refine ⟨by simpa only [original] using raw,?_,?_,?_,?_⟩
  · convert bs using 1
    simp only [basis,List.length_append,List.length_cons,List.length_ofFn,List.length_nil,tailLen,header]
    omega
  · apply stored_pair
    convert es using 1
    simp only [scale,basis,List.length_append,List.length_cons,List.length_ofFn,List.length_nil,tailLen,header]
    omega
  · apply stored_pair
    convert ds using 1
    simp only [meshPtr,scale,basis,wordsQ,List.length_append,List.length_cons,List.length_ofFn,List.length_nil,tailLen,header]
    omega
  · convert cs using 1
    simp only [node,meshPtr,scale,basis,wordsQ,List.length_append,List.length_cons,List.length_ofFn,List.length_nil,tailLen,header]
    omega

private def addrOps : Ops :=
  [.const 114 2, .const 115 4, .mul 116 27 27, .mul 116 116 114,
   .add 110 116 27, .add 110 110 115, .add 110 110 0,
   .add 111 110 116, .add 112 111 114, .add 113 112 114]

def addresses : Text := block addrOps
def writes : Finset ℕ := Finset.Icc 110 116

structure Addressed (w : Window) (n : ℕ) (m : Memory) : Prop where
  basis : m 110 = basis w n
  scale : m 111 = scale w n
  mesh : m 112 = meshPtr w n
  node : m 113 = node w n

private def ratOps : Ops :=
  [.const 117 1, .load 67 111, .add 118 111 117, .load 68 118,
   .load 48 112, .add 119 112 117, .load 49 119]

def readRationals : Text := block ratOps
def ratWrites : Finset ℕ := {48,49,67,68,117,118,119}

private theorem bankAddr (r : Fin 256) : bank.address 0 r = r.val := Nat.zero_add _

local macro "wire_eval" : tactic => `(tactic|
  simp (config := {failIfUnchanged := false}) (disch := omega) only [
    addrOps,ratOps,evalBlock,safeBlock,safeOp,writesIn,Named.Op.lower,bankAddr,
    Op.instruction,Op.eval,Op.writeAddress,operands,memoryAddresses,Finsupp.update_apply,
    List.mem_cons,List.not_mem_nil,or_false,or_imp,forall_and,forall_eq,
    Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceEqDiff,Int.toNat_natCast,Finset.mem_Icc,
    ite_true,ite_false, *] <;>
  (repeat' apply And.intro) <;>
  first | trivial | rfl | (intro d h; cases h) | omega | skip)

theorem addresses_path {w : Window} {m : Memory} {n : ℕ}
    (base : m 0 = w.ptr) (dim : m 27 = n) (room : node w n ≤ w.hi) :
    let u := evalBlock addrOps m
    Steps w addresses m u 10 ∧ SameOutside writes m u ∧ Addressed w n u := by
  have low := w.above
  have top : w.ptr+2*(n*n)+n+4+2*(n*n)+4 ≤ w.hi := by
    simpa [node,meshPtr,scale,basis,Nat.add_assoc] using room
  have widths (i : ℕ) (h : i ≤ w.hi) : bits (i : ℤ) ≤ (w.env 0).width := address_word h
  have nW := widths n (by omega)
  have pW := widths w.ptr (by omega)
  have two : bits (2 : ℤ) ≤ (w.env 0).width := widths 2 (by omega)
  have four : bits (4 : ℤ) ≤ (w.env 0).width := widths 4 (by omega)
  have sqW : bits ((n : ℤ)*n) ≤ (w.env 0).width := by
    exact_mod_cast widths (n*n) (by omega)
  have calcW (i : ℕ) (h : i ≤ w.hi) : bits (i : ℤ) ≤ (w.env 0).width := widths i h
  have e0 : (n : ℤ)*n*2 = (2*(n*n) : ℕ) := by push_cast; ring
  have e1 : ((2*(n*n) : ℕ) : ℤ)+n = (2*(n*n)+n : ℕ) := by push_cast; ring
  have e2 : ((2*(n*n)+n : ℕ) : ℤ)+4 = (2*(n*n)+n+4 : ℕ) := by push_cast; ring
  have e3 : ((2*(n*n)+n+4 : ℕ) : ℤ)+w.ptr = basis w n := by unfold basis; push_cast; ring
  have e4 : (basis w n : ℤ)+(2*(n*n) : ℕ) = scale w n := by simp [scale]
  have e5 : (scale w n : ℤ)+2 = meshPtr w n := by simp [meshPtr]
  have e6 : (meshPtr w n : ℤ)+2 = node w n := by simp [node]
  have wz := calcW (2*(n*n)) (by omega)
  have wd := calcW (2*(n*n)+n) (by omega)
  have wf := calcW (2*(n*n)+n+4) (by omega)
  refine ⟨Steps.block _ (by wire_eval),evalBlock_frame (by unfold writes; wire_eval),⟨?_,?_,?_,?_⟩⟩ <;>
    wire_eval

theorem read_rationals_path {w : Window} {m : Memory} {n B : ℕ} {ell delta : ℚ}
    (p : Addressed w n m) (ep : Rational.Pair m (scale w n) ell)
    (dp : Rational.Pair m (meshPtr w n) delta)
    (ew : Rational.Width ell B) (dw : Rational.Width delta B)
    (room : node w n ≤ w.hi) (fit : B ≤ (w.env 0).width) :
    let u := evalBlock ratOps m
    Steps w readRationals m u 7 ∧ SameOutside ratWrites m u ∧
      Rational.Pair u 67 ell ∧ Rational.Pair u 48 delta := by
  have above := w.above
  have lo : w.ptr ≤ scale w n := by unfold scale basis; omega
  have dlow : scale w n+2 = meshPtr w n := rfl
  have endRoom : meshPtr w n+2 ≤ w.hi := room
  have ws := address_word (w := w) (addr := scale w n) (by omega)
  have wd := address_word (w := w) (addr := meshPtr w n) (by omega)
  have ws1 := address_word (w := w) (addr := scale w n+1) (by omega)
  have wd1 := address_word (w := w) (addr := meshPtr w n+1) (by omega)
  have w1 : bits (1 : ℤ) ≤ (w.env 0).width := address_word (by omega : 1 ≤ w.hi)
  have se : (scale w n : ℤ)+1 = (scale w n+1 : ℕ) := by omega
  have de : (meshPtr w n : ℤ)+1 = (meshPtr w n+1 : ℕ) := by omega
  have e0 := ep.num
  have e1 := ep.den
  have d0 := dp.num
  have d1 := dp.den
  have es := p.scale
  have ds := p.mesh
  have en := ew.num
  have ed := ew.den
  have dn := dw.num
  have dd := dw.den
  have sn (i : ℕ) (hi : i < 258) : scale w n ≠ i := by omega
  have dn' (i : ℕ) (hi : i < 258) : meshPtr w n ≠ i := by omega
  have sn1 (i : ℕ) (hi : i < 258) : scale w n+1 ≠ i := by omega
  refine ⟨Steps.block _ (by wire_eval),evalBlock_frame (by unfold ratWrites; wire_eval),
    ⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> wire_eval

end LinftySVP.Layered.Main.Impl.Leaf.Wire
