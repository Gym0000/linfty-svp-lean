import LinftySVP.Layered.Impl.ReduceBasis.ShortPageReserve

/-! Addresses used by both primal and dual nested queries, including the
short, loop, tour, sweep, move, and dual frames. No provider is relocated. -/
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 C5.Widths

def queryBase {m d k hist} (l : SlideShort.Layout m d k hist)
    (past : List Query) (r : ℕ) (dual : Bool) (room : SlideArena.OneRoom l past r) :=
  let child := (SlideArena.moveLayout l past r dual room).child
  if dual then (SlideDualMove.child child).ask.work else child.ask.work

theorem queryBase_le {m d k hist N} (l : SlideShort.Layout m d k hist)
    (past : List Query) (r : ℕ) (dual : Bool) (room : SlideArena.OneRoom l past r)
    (hm : m ≤ N) (hd : d ≤ N) (hr : r ≤ N) :
    queryBase l past r dual room ≤ l.work+672+100*(N+2)^2 := by
  cases dual <;>
    simp only [queryBase,SlideArena.moveLayout,SlideMove.Layout.child,SlideMove.Layout.work,
      SlideMove.Layout.wp,SlideMove.Layout.vp,SlideMove.Layout.ap,SlideMove.Layout.cp,
      SlidePrimal.Layout.ask,SlidePrimal.Layout.cp,SlideDualMove.child,SlideDualMove.work,
      SlideDualMove.UVpos,SlideDualMove.Wpos,SlideDualMove.Cpos,SlideDualMove.Vpos,
      SlideDualMove.Upos,SlideDualMove.Dpos,SlideArena.moveFp,SlideArena.sweepFp,
      SlideArena.tables,SlideTour.Tables.work,SlideTour.Tables.right,SlideTour.Tables.left,
      SlideTour.Tables.y,SlideTour.Tables.x,SlideTour.Tables.q,SlideInner.loopWork,
      SlideInner.loopFp,Bool.false_eq_true,ite_false,ite_true] <;> nlinarith

theorem queryBase_high {m d k hist} (l : SlideShort.Layout m d k hist)
    (past : List Query) (r : ℕ) (dual : Bool) (room : SlideArena.OneRoom l past r) :
    257 < queryBase l past r dual room := by
  let child := (SlideArena.moveLayout l past r dual room).child
  have h1 := child.basisEnd
  have h2 := child.logBeforeB
  have h3 := child.descEnd
  have h4 := child.high
  change 257 < if dual then (SlideDualMove.child child).ask.work else child.ask.work
  cases dual <;> simp only [Bool.false_eq_true,ite_false,ite_true,
    SlideDualMove.child,SlidePrimal.Layout.ask,SlidePrimal.Layout.cp,SlideDualMove.work,
    SlideDualMove.UVpos,SlideDualMove.Wpos,SlideDualMove.Cpos,SlideDualMove.Vpos,
    SlideDualMove.Upos,SlideDualMove.Dpos] <;> omega

theorem query_offset {a : Input} {A : RationalBasis a.n}
    (reachable : Top.ReachableRequest a A) (j : Fin a.n) (large : 64 ≤ a.n-j.val)
    (fp : ℕ) (high : 257 < fp) (past : List Query) (r : ℕ) (dual : Bool)
    (hr : r ≤ a.n) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let l := SlideShort.canonical (@exactMV) (SlideOracleV2.shortArgs B (blockLength (a.n-j.val))) fp high
    ∀ room : SlideArena.OneRoom l past r,
      queryBase l past r dual room ≤ fp+(a.n+a.S+2)^1901 := by
  intro B l room
  let x := a.n+a.S+2
  have hx : 2 ≤ x := by dsimp [x]; omega
  have hn : a.n ≤ x := by dsimp [x]; omega
  have old := outer_offset reachable j large fp high
  have base := queryBase_le l past r dual room le_rfl (Nat.sub_le ..) hr
  have pad : 672+100*(a.n+2)^2 ≤ x^1900 := by
    calc
      _ ≤ 672+100*(x+2)^2 := by gcongr
      _ ≤ _ := by c5_matrix_bound hx
  have twice : x^1900+x^1900 ≤ x^1901 := by
    rw [show (1901 : ℕ)=1900+1 from rfl,pow_succ x 1900]
    simpa only [Nat.mul_two] using Nat.mul_le_mul_left (x^1900) hx
  change l.work+96 ≤ fp+x^1900 at old
  change _ ≤ fp+x^1901
  omega

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
