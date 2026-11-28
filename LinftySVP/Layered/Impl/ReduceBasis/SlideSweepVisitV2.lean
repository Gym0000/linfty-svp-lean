import LinftySVP.Layered.Impl.ReduceBasis.SlideTraceBoundsV2
import LinftySVP.Layered.Impl.ReduceBasis.SlideFullSweep

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSweepFrame
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke
open SlideShort (Layout)
open SlideArena (tables sweepFp moveFp moveLayout)

noncomputable def moveFeeV2 {m d k total} (o : Oracle) (B : Mat m d) (U : Change d) (l : Layout m d k total) (s : Ledger)
    (i n : ℕ) (hit : SlideArena.Prefix (s.calls++(C5.moveAt o B U i n false).calls) total) :=
  let a := moveLayout l s.calls n false (SlideArena.moveRoom o B U l s.calls i n false hit)
  166+SlideVisitV2.movePrice o a B U i false

/-- Genuine selected sweepMove, including both argument stores, the selected
primal moveAt transaction and restoration of all six low controls. -/
theorem moveV2 {m d k total} (o : Oracle) (provider : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (visits : ∀ q∈total, SlideVisitV2.Visit provider hi q.basis) (l : Layout m d k total) (B : Mat m d)
    (U : Change d) (s : Ledger) (top i n : ℕ) (bounds : SlideVisitV2.Bound l hi top) (hn : n≤d)
    (hit : SlideArena.Prefix (s.calls++(C5.moveAt o B U i n false).calls) total) :
    let r := C5.moveAt o B U i n false
    let v := view l B top
    Paid (SlideVisitV2.sweepMoveText provider.code) v.area (SlideSweep.args v k U s i n)
      (SlideSweep.returned v k r.out (s.afterRun r) i n) (moveFeeV2 o B U l s i n hit) := by
  intro r v
  let f := sweepFp l
  let w := moveFp l
  let rm := SlideArena.moveRoom o B U l s.calls i n false hit
  let a := moveLayout l s.calls n false rm
  let x := low d k i n
  have one := SlideHistory.moveAt_calls o B U i n false
  change r.calls=_ at one
  have length : (s.calls++r.calls).length=s.calls.length+1 := by simp [one]
  have amount : SlidePort.wordsUsed (s.calls++r.calls)=SlidePort.wordsUsed s.calls+n+2*(m*n) := by
    rw [SlideDurable.used_append,one]; simp [SlidePort.wordsUsed,SlideHistory.record,Nat.add_assoc,Nat.mul_assoc]
  have descCap := hit.count
  have dataCap := hit.data
  change (s.calls++r.calls).length ≤ total.length at descCap
  change SlidePort.wordsUsed (s.calls++r.calls) ≤ SlidePort.wordsUsed total at dataCap
  rw [length] at descCap; rw [amount] at dataCap
  have limit : SlideVisitV2.moveTop hi a false ≤ top := bounds.paysArea s.calls n hn false rm
  have space := bounds.frames
  have sub := SlideVisitV2.invokeMoveV2 o provider a B U i false (SlideVisitV2.atMove visits B U false hit) f 0 1 2 10 18 19 40 10 s.ops s.peak x
    (by dsimp [f]; tour_arena_bounds l) le_rfl
    (by change l.data+SlidePort.wordsUsed s.calls+n+2*(m*n) ≤ sweepFp l; tour_arena_bounds l)
    ⟨by change 257<(tables l).p; tour_arena_bounds l,Or.inl (by change (tables l).p+2*(d*d) ≤ sweepFp l; tour_arena_bounds l)⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have go : Paid (SlideCalls.invoke (SlideVisitV2.moveAtText provider.code) (SlideMove.parentBindings 0 1 2 10 18 19 40 10))
      v.area (SlideShort.WithHistory l (staged l B U s i n) s.calls)
      (SlideSweep.returned v k r.out (s.afterRun r) i n) (97+SlideVisitV2.movePrice o a B U i false+63) := by
    apply SlideInstall.keepPaid sub (by intro j hj; change j∈area l top; dsimp only [a,f] at *; sweep_move_bounds l)
    · intro u h
      refine ⟨Journal.read (j := Journal.entry (staged l B U s i n)) (fun _ hm => known_of_mem h.1 hm) ?_,h.2⟩
      slide_read_sources
    · intro u z h fr out
      have ctx := Journal.record (j := Journal.entry (staged l B U s i n)) (fun _ mem => known_of_mem h.1 mem) fr out.1
      let old := s.ops+r.localOps
      let pk := max s.peak r.peak
      let args := [reg 4 d,reg 5 k,reg 6 i,reg 7 n]
      let frozen := fixed l B++[reg 8 0,field f 12 old,field f 13 pk,field f 14 (l.desc+5*s.calls.length+5),
        field f 15 (l.data+SlidePort.wordsUsed s.calls+n+2*(m*n)),field f 16 (s.calls.length+1),change (tables l).p r.out]
      have actual : SlideMemory.Known (args++frozen) z := by
        apply Journal.read ctx
        slide_read_sources
        all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
        all_goals dsimp only [a,f,w] at *; sweep_move_bounds l
      obtain ⟨regs,stored⟩ := (known_append _ _ _).mp actual
      have output : SlideMemory.Known (payload l B r.out (s.afterRun r)) z := by
        simpa only [payload,Ledger.afterRun,frozen,old,pk,f,length,amount,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using stored
      exact ⟨⟨⟨⟨output,out.2⟩,(scalar_holds ..).mp regs.1,(scalar_holds ..).mp regs.2.1⟩,
        (scalar_holds ..).mp regs.2.2.1⟩,(scalar_holds ..).mp regs.2.2.2.1⟩
  have all := SlideLink.paid putArgs _ (stage l B U s top i n hit.left) (go.seq (SlideStraightCost.paid (SlideSwitch.skip _ _) rfl))
  exact all.widen (fun _ h => h) (fun _ h => h) (by
    change 6+(97+SlideVisitV2.movePrice o a B U i false+63+0) ≤ 166+SlideVisitV2.movePrice o a B U i false; omega)

end LinftySVP.Layered.Main.Impl.ReduceBasis.SlideSweepFrame
