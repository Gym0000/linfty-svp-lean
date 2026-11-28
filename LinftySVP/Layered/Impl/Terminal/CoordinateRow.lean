import LinftySVP.Layered.Impl.Terminal.CoordinateNext
import LinftySVP.Layered.Impl.Terminal.CoordinatePrefix
import LinftySVP.Layered.Impl.Terminal.CountedRows
import LinftySVP.Layered.Impl.Terminal.DifferenceLoop

noncomputable section
namespace LinftySVP.Layered.Main.Impl.Terminal.Label
open Algorithm Structured Model Kit Termination Search.Terminal
open private Machine.coordinate from LinftySVP.Layered.Impl.Terminal.Index

private theorem cell_preserved {px pz pc q : ℕ} {r : Fraction} {m v : Memory}
    (h : Cell px pz pc r q m) (keep : ∀ j ∈ ({110,111,112,113,114,127}:Finset ℕ), v j=m j) : Cell px pz pc r q v :=
  ⟨(keep _ (by decide)).trans h.xp,(keep _ (by decide)).trans h.zp,(keep _ (by decide)).trans h.cp,
    (keep _ (by decide)).trans h.numerator,(keep _ (by decide)).trans h.denominator,(keep _ (by decide)).trans h.code⟩

private theorem constants_preserved {ell : ℚ} {m v : Memory} (h : Constants ell m)
    (keep : ∀ j ∈ ({125,126,240,241,242}:Finset ℕ), v j=m j) : Constants ell v :=
  ⟨(keep _ (by decide)).trans h.ellNum,(keep _ (by decide)).trans h.ellDen,(keep _ (by decide)).trans h.zero,
    (keep _ (by decide)).trans h.one,(keep _ (by decide)).trans h.two⟩

def rowWrites := insert 128 (insert ctl cellWrites)

theorem coordinate_row (a : Input) {w : Window} {m : Memory} (ell : ℚ) (c : Fin a.n → ℤ) (x z : Vec a.n)
    (px pz pc : ℕ) (rawX : Difference.VectorAt m px x) (rawZ : Difference.VectorAt m pz z)
    (rawC : ∀ j : Fin a.n, m (pc+j.val)=c j)
    (lowX : 256 < px) (lowZ : 256 < pz) (lowC : 256 < pc)
    (xEnd : px+2*a.n ≤ w.hi) (zEnd : pz+2*a.n ≤ w.hi) (cEnd : pc+a.n ≤ w.hi)
    (xb : ∀ j, ratFits (x j) (payloadBits a)) (zb : ∀ j, ratFits (z j) (payloadBits a))
    (eb : ratFits ell (payloadBits a)) (cb : ∀ j, bits (c j) ≤ coefficientBits a) (wide : stdWidth a ≤ w.width)
    (constants : Constants ell m) (enter : Cell px pz pc ⟨0,1⟩ 0 m) (count : m 128=a.n) :
    ∃ u k, Steps w (Machine.counted 128 Machine.coordinate) m u k ∧ k ≤ 37*a.n+3 ∧ SameOutside rowWrites m u ∧
      Cell (px+2*a.n) (pz+2*a.n) (pc+a.n) (accumulate c x z) (Masks.encode (category (Model.inside ell) x)) u := by
  let I := fun i t => Cell (px+2*i) (pz+2*i) (pc+i) (sumPrefix c x z i) (maskPrefix ell x i) t ∧
    Constants ell t ∧ ∀ j, 256 < j → t j=m j
  have stable (i : ℕ) (t : Memory) (dst : ℕ) (v : ℤ) (at_ : dst=(128 : Fin 256).val ∨ dst=ctl) (h : I i t) : I i (t.update dst v) := by
    obtain ⟨cell,C,heap⟩ := h
    have same (j : ℕ) (ne : j≠128 ∧ j≠256) : (t.update dst v) j=t j := by
      rcases at_ with rfl|rfl <;> simp [Finsupp.update_apply,show ctl=256 by rfl,ne.1,ne.2]
    exact ⟨cell_preserved cell (fun j hj => same j (by simp at hj; omega)),
      constants_preserved C (fun j hj => same j (by simp at hj; omega)),fun j hi => (same j (by omega)).trans (heap j hi)⟩
  have extended : w.width ≤ (w.env 0).width := by simp [Window.env]; omega
  have ncost := Nat.le_self_pow (by decide : (6:ℕ)≠0) (magnitude a)
  have small : a.n+2 ≤ magnitude a := by unfold magnitude; omega
  have W : 100*(magnitude a)^6 ≤ w.width := wide
  have step (i : ℕ) (hi : i < a.n) (t : Memory) (h : I i t) (_ : t 128=((a.n-i : ℕ):ℤ)) (_ : t 241=1) :
      ∃ u k, Steps w Machine.coordinate t u k ∧ k ≤ 33 ∧ SameOutside cellWrites t u ∧ I (i+1) u := by
    obtain ⟨cur,C,same⟩ := h
    let j : Fin a.n := ⟨i,hi⟩
    have xx : m (px+2*i)=(x j).num ∧ m (px+2*i+1)=((x j).den : ℤ) := ⟨(rawX j).num,(rawX j).den⟩
    have zz : m (pz+2*i)=(z j).num ∧ m (pz+2*i+1)=((z j).den : ℤ) := ⟨(rawZ j).num,(rawZ j).den⟩
    have budget := (row_room a hi.le).trans (wide.trans extended)
    have mw : bits ((maskPrefix ell x i : ℕ):ℤ) ≤ i := Nat.size_le.mpr (mask_small ell x i hi.le)
    obtain ⟨u,k,run,cost,f,after⟩ := coordinate_checked (w := w) (sumPrefix c x z i) (maskPrefix ell x i) ell (x j) (z j) (c j)
      (rowBits a i) (payloadBits a) (coefficientBits a) i cur C (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      ((same _ (by omega)).trans xx.1) ((same _ (by omega)).trans xx.2) ((same _ (by omega)).trans zz.1) ((same _ (by omega)).trans zz.2)
      ((same _ (by omega)).trans (rawC j)) (sum_fits a c x z i hi.le cb xb zb) (xb j) (zb j) eb (cb j) mw (by omega) (by omega)
    have next : Cell (px+2*(i+1)) (pz+2*(i+1)) (pc+(i+1)) (sumPrefix c x z (i+1)) (maskPrefix ell x (i+1)) u := by
      rw [sum_next c x z j,mask_next ell x j,← digit_eq ell x j]
      simpa only [j,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using after
    have reg : Disjoint ({125,126,240,241,242}:Finset ℕ) cellWrites := by decide
    have bounded : cellWrites ⊆ Finset.range 257 := by decide
    exact ⟨u,k,run,cost,f,next,constants_preserved C (fun j hj => f j (Finset.disjoint_left.mp reg hj)),
      fun j hi => (f j (fun a => by have := Finset.mem_range.mp (bounded a); omega)).trans (same j hi)⟩
  have init : I 0 m := ⟨by simpa only [Nat.mul_zero,Nat.add_zero,sumPrefix,maskPrefix,List.take_zero,List.foldl_nil] using enter,
    constants,fun _ _ => rfl⟩
  obtain ⟨u,k,loop,cost,f,after,_,_⟩ := counted_rows (w := w) (r := 128) a.n 33 I (by change 256 < w.hi; omega) (by omega)
    (by decide) (by decide) (by decide) stable step init count constants.one
  exact ⟨u,k,loop,cost,f,by simpa only [sum_full,mask_full] using after⟩

end LinftySVP.Layered.Main.Impl.Terminal.Label
