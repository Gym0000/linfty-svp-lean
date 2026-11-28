import LinftySVP.Layered.Enumeration.Impl.Collect.CoordinateStart

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Collect

open Algorithm Structured LinftySVP.Layered.Main Main.Model Main.Impl.Kit Main.Impl
open Main.Impl.Leaf.Copy (Stored)
open scoped Classical BigOperators
open private Candidate.vector_coordinates Candidate.Coordinates
  Candidate.IntegerPreimage.counted Candidate.IntegerPreimage.times_power
  from LinftySVP.Layered.Impl.Candidate

set_option linter.unusedSimpArgs false

def nonzeroWrites : Finset ℕ := {56,57,58,59,256}

def numeratorAt {n : ℕ} (x : Vec n) (i : ℕ) : ℤ :=
  if hi : i < n then (x ⟨i,hi⟩).num else 0

def squares {n : ℕ} (x : Vec n) (i : ℕ) : ℤ :=
  ∑ j ∈ Finset.range i, numeratorAt x j * numeratorAt x j

theorem squares_nonneg {n : ℕ} (x : Vec n) (i : ℕ) : 0 ≤ squares x i :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem squares_positive {n : ℕ} (x : Vec n) : 0 < squares x n ↔ x ≠ 0 := by
  refine ⟨by rintro h rfl; simp [squares,numeratorAt,Pi.zero_apply] at h, fun h => ?_⟩
  obtain ⟨i,hi⟩ : ∃ i : Fin n, x i ≠ 0 := by by_contra! hz; exact h (funext hz)
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨i.val,Finset.mem_range.mpr i.isLt,mul_self_pos.mpr (by simpa only [numeratorAt, dite_eq_left i.isLt, Rat.num_ne_zero] using hi)⟩

theorem numerator_word {a : Input} {x : Vec a.n} (width : WordBound a (wordsV x)) (i : ℕ) :
    bits (numeratorAt x i) ≤ payloadBits a := by
  by_cases h : i < a.n
  · rw [numeratorAt,dite_eq_left h]
    exact width _ (List.mem_flatten.mpr ⟨wordsQ (x ⟨i,h⟩),List.mem_ofFn.mpr ⟨⟨i,h⟩,rfl⟩,by simp [wordsQ]⟩)
  · rw [numeratorAt,dite_eq_right h]; exact Nat.zero_le _

private theorem square_word_bound {z : ℤ} {T : ℕ} (hw : bits z ≤ T) :
    (z*z).natAbs ≤ 2^(2*T) := by
  have small := (Nat.size_le.mp hw).le; rw [Int.natAbs_mul,two_mul,pow_add]; exact Nat.mul_le_mul small small

private theorem sum_word_bound {a : Input} {x : Vec a.n} (width : WordBound a (wordsV x))
    {i : ℕ} (count : i ≤ a.n) :
    (squares x i).natAbs ≤ 2^(2*payloadBits a+a.n) := by
  let T := payloadBits a
  have each (j : ℕ) : numeratorAt x j*numeratorAt x j ≤ ((2^(2*T) : ℕ) : ℤ) := by
    have e := Int.ofNat_le.mpr (square_word_bound (numerator_word width j))
    rwa [Int.natCast_natAbs,abs_of_nonneg (mul_self_nonneg _)] at e
  have leSum : squares x i ≤ ((i*2^(2*T) : ℕ) : ℤ) :=
    (Finset.sum_le_sum fun j _ => each j).trans_eq (by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Int.natCast_mul])
  have he : (squares x i).natAbs ≤ i*2^(2*T) :=
    Int.ofNat_le.mp (by rwa [Int.natCast_natAbs,abs_of_nonneg (squares_nonneg x i)])
  exact he.trans ((Nat.mul_le_mul_right (2^(2*T)) count).trans (Candidate.IntegerPreimage.times_power a.n (2*T)))

def ZeroScan (a : Input) (x : Vec a.n) (b : ℕ) (m : Memory) (i : ℕ) (u : Memory) : Prop :=
  SameOutside nonzeroWrites m u ∧ u 56 = squares x i ∧
    u 57 = ((a.n-i : ℕ) : ℤ) ∧ u 58 = ((b+2*i : ℕ) : ℤ)

private theorem nonzeroItem_path {p : Prices} {a : Input} {x : Vec a.n}
    {m u : Memory} {b i : ℕ}
    (input : ZeroScan a x b m i u) (lt : i < a.n)
    (lo : 257 < b) (hi : b+2*a.n ≤ (p.window a).hi)
    (one : m 4 = 1) (two : m 6 = 2)
    (data : Candidate.Coordinates m b 2 (List.ofFn x)) (width : WordBound a (wordsV x)) :
    Path (p.window a) nonzeroWrites (block nonzeroItem) u 5 (ZeroScan a x b m (i+1)) := by
  let z := numeratorAt x i; let acc := squares x i
  obtain ⟨same,racc,left,src⟩ := input
  have r1 := (same 4 (by decide)).trans one; have r2 := (same 6 (by decide)).trans two
  have atCell : u (b+2*i) = z := by
    have h := (data i (by simpa using lt)).1
    rw [same _ (by simp [nonzeroWrites]; omega),show z = (x ⟨i,lt⟩).num by simp [z,numeratorAt,lt]]
    simpa only [List.getElem_ofFn,Nat.mul_comm] using h
  have bw := payload_width p a
  have wz : bits z ≤ ((p.window a).env 0).width := (numerator_word width i).trans (by omega)
  have squareWidth := bits_of_natAbs (w := p.window a) (square_word_bound (numerator_word width i)) (by omega)
  have sumWidth := bits_of_natAbs (w := p.window a) (sum_word_bound width lt.le) (by omega)
  have diff : ((a.n-i : ℕ) : ℤ)-1 = ((a.n-(i+1) : ℕ) : ℤ) := by omega
  have advance : ((b+2*i : ℕ) : ℤ)+2 = ((b+2*(i+1) : ℕ) : ℤ) := by omega
  have sum : squares x (i+1) = acc + z*z := by simp [squares,Finset.sum_range_succ,acc,z]
  have castAddr : ((b : ℤ)+2*i).toNat = b+2*i := by omega
  have wr : writesIn nonzeroWrites nonzeroItem u := by collect_eval [nonzeroWrites,nonzeroItem]
  have safe : safeBlock (p.window a) nonzeroItem u := by
    collect_eval [nonzeroItem,src,atCell,wz,racc,r1,r2,left,squareWidth,sumWidth,castAddr]
  refine ⟨_,5,Steps.block _ safe,le_rfl,evalBlock_frame wr,same.trans (evalBlock_frame wr),?_⟩
  collect_eval [nonzeroItem,src,atCell,racc,r1,r2,left,diff,advance,sum,castAddr]

theorem nonzeroScan_path {p : Prices} {a : Input} {w : Window} {x : Vec a.n} {m : Memory}
    (hi : w.hi ≤ (rootWindow a).hi) (pkt : PacketData w (coordinatePayload a x) m)
    (regs : CoordinateRegs a w m) (width : WordBound a (wordsV x)) :
    Path (p.window a) nonzeroWrites nonzeroScan m (8*a.n+6)
      (fun u => (0 < u 56 ↔ x ≠ 0) ∧ bits (u 56) ≤ ((p.window a).env 0).width) := by
  let b := w.ptr+2+2*(a.n*a.n)
  have top : w.hi ≤ (p.window a).hi := globalHi p a hi; have above := w.above
  have room := pkt.room; rw [coordinatePayload_length] at room
  have len : b+2*a.n ≤ (p.window a).hi := by dsimp [b]; omega
  have blo : 257 < b := by dsimp [b]; omega
  have ctrl : ctl < (p.window a).hi := by change 256 < (p.window a).hi; omega
  have vec := stored_right (xs := wordsB a.B) pkt.word
  rw [basisLength,show w.ptr+1+(1+2*(a.n*a.n)) = b by dsimp [b]; omega] at vec
  obtain ⟨one,zero,two,dim,ptr⟩ := regs
  have safe : safeBlock (p.window a) nonzeroStart m := by collect_eval [nonzeroStart,zero,dim,ptr]
  have startWrites : writesIn nonzeroWrites nonzeroStart m := by collect_eval [nonzeroWrites,nonzeroStart]
  let u := evalBlock nonzeroStart m
  have initial : ZeroScan a x b m 0 u := by
    refine ⟨evalBlock_frame startWrites,?_⟩; collect_eval [u,nonzeroStart,zero,dim,ptr,squares]
  have transfer (i : ℕ) (_ : i ≤ a.n) (v : Memory) (h : ZeroScan a x b m i v) :
      ZeroScan a x b m i (v.update ctl 1) := by
    obtain ⟨f,hs,hr,hp⟩ := h
    exact ⟨f.update (by decide) _,by simpa [control_eq] using hs,by simpa [control_eq] using hr,
      by simpa [control_eq] using hp⟩
  obtain ⟨z,k,loop,paid,fz,out⟩ := Candidate.IntegerPreimage.counted (r := 57) (K := 5)
    ctrl (by decide : ctl ∈ nonzeroWrites) (show a.n ≤ (p.window a).hi by omega)
    (ZeroScan a x b m) (fun _ _ _ h => h.2.2.1) transfer
    (fun _ h _ inv => nonzeroItem_path inv h blo len one two (Candidate.vector_coordinates x vec) width)
    0 (Nat.zero_le _) u initial
  have wb := payload_width p a
  exact ⟨z,3+k,(Steps.block _ safe).seq loop,by omega,out.1,
    out.2.1 ▸ squares_positive x, out.2.1 ▸ bits_of_natAbs (sum_word_bound width le_rfl) (by omega)⟩

end LinftySVP.Layered.Enumeration.Impl.Collect
