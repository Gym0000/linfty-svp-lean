import LinftySVP.Layered.Impl.ReduceBasis.TopFillShortLayout
import LinftySVP.Layered.Impl.ReduceBasis.TopC5Remaining
import LinftySVP.Layered.Proofs.C5.WidthsExplicitWords

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.Top
open Algorithm Structured Model Kit ArrayKernel C5 MV SlideSteps Preprocessing FasterSVP.GDD26
open SlideMemory (Slice Known reg field basis)

/-- The width scale also has a concrete bound in the original input size. -/
theorem fillScaleUpper (a : Input) : Widths.scale a≤(a.n+a.S+2)^2 := by
  let x := a.n+a.S+2
  have hx : 2≤x := by dsimp [x]; omega
  have hn : a.n≤x := by dsimp [x]; omega
  have hs : a.S≤x := by dsimp [x]; omega
  have hs' : size a.B≤x := hs
  have payload : payloadBits a≤x^500 := by
    simp only [payloadBits,bootstrapBits,primeBits,meshBits,determinantEncodingBound,candidateEncodingBound,
      scaleCountBound,hMajor,depthSearchBound,Implementation.ClosureThreshold.width,
      Implementation.ClosureThreshold.argument]
    rw [show a.n+a.S+2=x from rfl]
    have hsPow : size a.B≤x^1 := by simpa only [pow_one] using hs'
    simp only [← show a.S = size a.B from rfl]
    c5_width_bound hx
  have lt : Widths.scale a<x^2 := (Nat.nthRoot_lt_iff (by decide : 256≠0)).mpr (by
    rw [← pow_mul]
    exact payload.trans_lt (Nat.pow_lt_pow_right (by omega) (by decide : 500<2*256)))
  exact lt.le

def fillShortExtent (m d N : ℕ) :=
  96+2*(m*d)+4*(d*d)+d+5*N+N*((m+m+1)*d)+((m+m+1)*d)+m+d+N+1+2*d+5

theorem fillShortExtentPage {a : Input} {A : RationalBasis a.n} (reach : ReachableRequest a A)
    (j : Fin a.n) (large : 64≤a.n-j.val) :
    fillShortExtent a.n (a.n-j.val) (SlidePort.Entry.shortVia.slots (shortArgs (roundBlock A j)))≤page a.n a.S := by
  let x := a.n+a.S+2
  let M := roundBlock A j
  let N := SlidePort.Entry.shortVia.slots (shortArgs M)
  have hx : 2≤x := by dsimp [x]; omega
  have hn : a.n≤x := by dsimp [x]; omega
  have hd : a.n-j.val≤x := by omega
  have wm : C5.width M≤x^924 := (Widths.projected_power reach j).trans (by
    have le := Nat.pow_le_pow_left (fillScaleUpper a) 462
    simpa only [← pow_mul] using le)
  have bound := shortSlotsBound M large (Widths.projected_rank reach j)
  have slot : N≤x^1860 := bound.trans (by c5_width_bound hx)
  have extent : fillShortExtent a.n (a.n-j.val) N≤x^2048 := by
    calc _ ≤ fillShortExtent x x (x^1860) := by unfold fillShortExtent; gcongr
         _ ≤ _ := by unfold fillShortExtent; c5_width_bound hx
  have pageRoom := list_table_capacity a.n a.S _ extent
  have positive : 0<3^a.n := by positivity
  have le := Nat.le_mul_of_pos_right (fillShortExtent a.n (a.n-j.val) N) positive
  change fillShortExtent a.n (a.n-j.val) N≤page a.n a.S
  omega

theorem fillShortCapacity {a : Input} {w : Window} {A : RationalBasis a.n}
    (reach : ReachableRequest a A) (sz : sized w a 2 (wordsB A)) (j : Fin a.n) (large : 64≤a.n-j.val) :
    let cp := workBase (frameBase w a.n) a.n
    let d := a.n-j.val
    let N := SlidePort.Entry.shortVia.slots (shortArgs (roundBlock A j))
    (childAddrs cp a.n d N).scratch+((a.n+a.n+1)*d)+a.n+d+N+1≤w.hi ∧
      N+2*d+5<w.hi := by
  intro cp d N
  have cap := childRoom sz
  have span := fillShortExtentPage reach j large
  change cp+page a.n a.S≤w.hi at cap
  change fillShortExtent a.n d N≤page a.n a.S at span
  have eq : (childAddrs cp a.n d N).scratch+((a.n+a.n+1)*d)+a.n+d+N+1+2*d+5=
      cp+fillShortExtent a.n d N := by unfold childAddrs fillShortExtent; ring
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.Top
