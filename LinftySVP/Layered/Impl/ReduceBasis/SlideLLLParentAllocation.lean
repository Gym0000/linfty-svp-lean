import LinftySVP.Layered.Impl.ReduceBasis.SlideLLLCallerFee
import LinftySVP.Layered.Impl.ReduceBasis.SlideOracleV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open FasterSVP.GDD26 (intMatrixRat)
open SlideOracleV2 (extra)

private theorem positive_width {m d} (B : Mat m d) : 1≤width B := by unfold C5.width; omega

private theorem twoCredits {m d} (a : SlidePort.Args m d) (fp : ℕ) :
    (extra a.basis+extra a.basis) + SlideAsk.overhead a.basis a.coeff + SlideInstall.denseFee a.coeff +
      SlideInstall.meterFee a fp ≤ SlideInstall.debit a.basis a.coeff := by
  let n := SlideInstall.measureArg a
  let t := n+2
  let x := width a.basis+2
  let y := zwidth a.coeff+2
  have split : x+y+1 ≤ t := by
    have h₁ := positive_width (SlideInstall.shifted a)
    have h₂ := positive_width (SlideInstall.tailBasis a)
    have h₃ := positive_width (intMatrixRat (SlideInstall.installed a))
    dsimp [x,y,t,n,SlideInstall.measureArg]; omega
  have rank : d ≤ width a.basis := by unfold C5.width; omega
  have two : 2 ≤ t := by dsimp [t]; omega
  have controls : SlideInstall.setupFee + SlideTransfer.frameFee true d d ≤ 64*t^2 := by
    calc _ ≤ 64*(d+3)^2 := by
           rw [show SlideInstall.setupFee=204 from by decide]
           simp only [SlideTransfer.frameFee,SlideTransfer.tableFee,SlideTransfer.cellFee,ite_true]; nlinarith
         _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show d+3 ≤ t by dsimp [x,y] at split; omega) 2)
  have completion := Completion.stepBound_le_fee a.coeff
  change Completion.stepBound d (Completion.magnitude a.coeff).size ≤ 64*y^8 at completion
  have meters := SlideInstall.meterFee_le a fp
  have wrapper := SlideAsk.overhead_le a.basis a.coeff n (by dsimp [n,SlideInstall.measureArg]; omega)
  change SlideInstall.meterFee a fp ≤ 33+500*t^3 at meters
  change SlideAsk.overhead a.basis a.coeff ≤ 300*t^3 at wrapper
  have sq : t^2 ≤ t^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have pos : 1 ≤ t^3 := Nat.one_le_pow _ _ (by omega)
  have scale : 900 ≤ 64*t^4 := by have h := Nat.pow_le_pow_left two 4; norm_num at h; omega
  have admin : 900*t^3 ≤ 64*t^7 := by
    calc _ ≤ (64*t^4)*t^3 := Nat.mul_le_mul_right _ scale
         _ = _ := by ring
  have share (a : ℕ) (le : a ≤ t) : a^8 ≤ a*t^7 := by
    rw [pow_succ' a 7]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 7)
  have space : x^8 + y^8 + t^7 ≤ t^8 := by
    calc _ ≤ x*t^7 + y*t^7 + t^7 :=
           Nat.add_le_add_right (Nat.add_le_add (share x (by omega)) (share y (by omega))) _
         _ = (x+y+1)*t^7 := by ring
         _ ≤ t*t^7 := Nat.mul_le_mul_right _ split
         _ = _ := by ring
  change (32*x^8+32*x^8) + _ + (SlideInstall.setupFee + Completion.stepBound d (Completion.magnitude a.coeff).size +
    SlideTransfer.frameFee true d d) + SlideInstall.meterFee a fp ≤ 64*t^8
  omega

theorem wrapperReserve {m d} (B : Mat m d) (n : ℕ) (le : n≤d) :
    168+wrapperFee m n ≤ extra B := by
  let x := width B+2
  have low : 3≤x := by dsimp [x,C5.width]; omega
  have mh : m≤x := by dsimp [x,C5.width]; omega
  have dh : n≤x := by dsimp [x,C5.width]; omega
  have pair := Nat.mul_le_mul mh dh
  have square := Nat.mul_le_mul dh dh
  have ninth : 9≤x^2 := by simpa using Nat.pow_le_pow_left low 2
  have grow : 9*x^2 ≤ x^4 := by calc
    9*x^2 ≤ x^2*x^2 := Nat.mul_le_mul_right _ ninth
    _ = _ := by ring
  have last : x^4 ≤ x^8 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [wrapper_eq,SlideOracleV2.extra_eq]; change _≤32*x^8
  simp only [pow_two] at ninth grow
  omega

/-- The first install arithmetic debit pays all physical LLL marshalling
and all 168 primal frame instructions, as well as the query wrapper, the
provider's V2 advance, completion, transpose and width metering. The actual
numeric LLL and tidy have their entire own model charges available. -/
theorem primalBalance {m d} (o : Oracle) (a : SlidePort.Args m d) (fp : ℕ) (ans : (o a.basis).out=a.coeff) :
    let q := (C5.query o a.basis).work
    let x := extra a.basis
    let ask := SlideAsk.overhead a.basis a.coeff
    let pref := SlideInstall.denseFee a.coeff+SlideInstall.meterFee a fp
    let wrap := wrapperFee m (d-1)
    let bill := SlideInstall.debit a.basis a.coeff
    let used := x+ask+168+pref+wrap
    used ≤ bill ∧ q+used+(bill-used)+(C5.lll (SlideInstall.tailBasis a)).work+
      (C5.tidy a.basis (SlideInstall.finalChange a)).work=(C5.primal o a.basis).work := by
  intro q x ask pref wrap bill used
  have credit := twoCredits a fp
  have admin := wrapperReserve a.basis (d-1) (Nat.sub_le ..)
  refine ⟨(by (dsimp only [used,x,ask,pref,wrap,bill]; omega)),?_⟩
  have eq : (C5.primal o a.basis).work=q+(C5.install a.basis a.coeff).work := by
    rw [C5.primal,work_bind,←ans]; rfl
  rw [eq,SlideInstall.work_split]
  change _=q+(bill+(C5.lll (SlideInstall.tailBasis a)).work+(C5.tidy a.basis (SlideInstall.finalChange a)).work)
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideLLL
