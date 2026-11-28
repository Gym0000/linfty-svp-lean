import LinftySVP.Layered.Impl.ReduceBasis.TopSelection
import LinftySVP.Layered.Impl.ReduceBasis.BasisPacket

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Kit C5 Preprocessing FasterSVP.GDD26 FasterSVP.GDD26.A4Math
open private C5.prefix_fuel C5.slideFuelBound from LinftySVP.Layered.Proofs.C5.Cost

/-- The root's live arrays precede the recyclable child cursor. -/
def projectBase (fp : ℕ) := fp+SlideCalls.frameWords
def recordBase (fp n : ℕ) := projectBase fp+2*(n*n)
def coeffBase (fp n : ℕ) := recordBase fp n+5
def embedBase (fp n : ℕ) := coeffBase fp n+n
def productBase (fp n : ℕ) := embedBase fp n+2*(n*n)
def workBase (fp n : ℕ) := productBase fp n+2*(n*n)

theorem queryRoom {fp n r : ℕ} (high : 257<fp) (rank : r≤n) :
    SlideQuery.Room (recordBase fp n) (coeffBase fp n) (workBase fp n) r := by
  constructor <;> simp only [workBase,productBase,embedBase,coeffBase,recordBase,projectBase,
    SlideCalls.frameWords] <;> omega

theorem rootWords (fp n : ℕ) : workBase fp n=fp+101+n+6*(n*n) := by
  unfold workBase productBase embedBase coeffBase recordBase projectBase SlideCalls.frameWords
  ring

/-- Storage for the root and the full square LLL numerical workspace already
fits one public page. This bound is independent of the packet address. -/
theorem numericRoom (fp n S : ℕ) : LLL.limit (workBase fp n) n n ≤ fp+page n S := by
  have lll : LLL.limit (workBase fp n) n n=fp+105+15*n+18*(n*n) := by
    unfold LLL.limit LLL.cacheBase LLL.vBase LLL.uBase SizePass.limit SizePass.baseR SizePass.baseU
      SizePass.baseC Gram.limit Gram.baseT Gram.baseQ Gram.baseV Gram.baseS Gram.baseG
    rw [rootWords]; ring
  have large := list_table_capacity n S (105+15*n+18*(n*n)) (by
    let x := n+S+2
    have two : 2≤x := by dsimp [x]; omega
    have one : 1≤x*x := by nlinarith
    have dim : n≤x := by dsimp [x]; omega
    have sq : n*n≤x*x := Nat.mul_le_mul dim dim
    have linear : n≤x*x := dim.trans (Nat.le_mul_self _)
    have k : 138 ≤ x^8 := (show 138≤2^8 by decide).trans (Nat.pow_le_pow_left two _)
    calc
      105+15*n+18*(n*n) ≤ 138*(x*x) := by omega
      _ ≤ x^8*x^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ k
      _ = x^10 := (pow_add x 8 2).symm
      _ ≤ x^2048 := Nat.pow_le_pow_right (by omega) (by decide))
  have positive : 0<3^n := by positivity
  have mul := Nat.le_mul_of_pos_right (105+15*n+18*(n*n)) positive
  rw [lll]; omega

theorem reservedTours (r k : ℕ) :
    SlideHistory.tourCount r k = (k-1-(r-k))+3 := by
  simp only [SlideHistory.tourCount,SlideHistory.sweepCount]
  omega

theorem squareRoom (r : ℕ) : max (2*(r*r)) r=2*(r*r) :=
  max_eq_left (by have := Nat.le_mul_self r; omega)

/-- Model-side upper bound on the canonical history reservation for a
full-rank projected suffix. The opaque MV workspace starts after it. -/
theorem shortSlotsBound {m d} (M : Mat m d) (hd : 64≤d) (rank : FullColRank M) :
    SlidePort.Entry.shortVia.slots (shortArgs M) ≤ (6*width M*width M+2)*(d+3)+1 := by
  have k := (C5.block_range hd).2.2
  have fuel := C5.prefix_fuel M rank (q := d-blockLength d) (Nat.sub_le ..)
  change SlideHistory.rounds M (blockLength d)*SlideHistory.tourCount d (blockLength d)+1 ≤ _
  rw [reservedTours]
  exact Nat.add_le_add_right (Nat.mul_le_mul fuel (by omega)) 1

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
