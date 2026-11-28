import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSweepFrame
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSweepInvoke

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory SlideInvoke
open SlideShort (Layout)
open SlideArena (tables sweepFp moveFp moveLayout)

open SlideSweepFrame

theorem sweepMoveP {m d k total} (win : Window) (o : Oracle) (provider : SlideOracleV2.Interface o) {hi : ℕ → ℕ} (providers : ∀ q∈total, SlideVisitV2.Visit provider hi q.basis) (l : Layout m d k total) (B : Mat m d)
    (U : Change d) (s : Ledger) (top i n : ℕ) (bounds : SlideVisitV2.Bound l hi top) (hn : n≤d)
    (hit : SlideArena.Prefix (s.calls++(C5.moveAt o B U i n false).calls) total) :
    let a := moveLayout l s.calls n false (SlideArena.moveRoom o B U l s.calls i n false hit)
    let r := C5.moveAt o B U i n false
    let v := view l B top
    moveFp l+96<win.hi → m<win.hi → d<win.hi → k<win.hi → i<win.hi →
    (s.ops+r.localOps).size ≤ (win.env 0).width → (max s.peak r.peak).size ≤ (win.env 0).width →
    Top.PFrag win (SlideVisitV2.moveAtText provider.code) (SlideMove.region a (SlideVisitV2.moveTop hi a false))
      (SlideMove.entry a B U i false) (SlideMove.returned a r) (SlideVisitV2.movePrice o a B U i false) →
    Top.PFrag win (SlideVisitV2.sweepMoveText provider.code) v.area (SlideSweep.args v k U s i n)
      (SlideSweep.returned v k r.out (s.afterRun r) i n) (moveFeeV2 o B U l s i n hit) := by
  intro a r v endAt mw dw kw iw bill peak child
  let f := sweepFp l
  let w := moveFp l
  let rm := SlideArena.moveRoom o B U l s.calls i n false hit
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
  have sub := invokeMoveP win o provider a B U i false child f 0 1 2 10 18 19 40 10 s.ops s.peak x
    (by dsimp [f]; tour_arena_bounds l) le_rfl
    (by change l.data+SlidePort.wordsUsed s.calls+n+2*(m*n) ≤ sweepFp l; tour_arena_bounds l)
    ⟨by change 257<(tables l).p; tour_arena_bounds l,Or.inl (by change (tables l).p+2*(d*d) ≤ sweepFp l; tour_arena_bounds l)⟩
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    endAt mw dw (hn.trans_lt dw) iw
    ⟨Top.abBelow dw,Top.abBelow kw,Top.abBelow iw,Top.abBelow (hn.trans_lt dw),Nat.zero_le _,Nat.zero_le _⟩ bill peak
  have go : Top.PFrag win (SlideCalls.invoke (SlideVisitV2.moveAtText provider.code) (SlideMove.parentBindings 0 1 2 10 18 19 40 10))
      v.area (SlideShort.WithHistory l (SlideSweepFrame.staged l B U s i n) s.calls)
      (SlideSweep.returned v k r.out (s.afterRun r) i n) (97+SlideVisitV2.movePrice o a B U i false+63) := by
    apply keepWindow sub (by intro j hj; change j∈area l top; dsimp only [a,f] at *; sweep_move_bounds l)
    · intro u h
      refine ⟨Journal.read (j := Journal.entry (SlideSweepFrame.staged l B U s i n)) (fun _ hm => known_of_mem h.1 hm) ?_,h.2⟩
      slide_read_sources
    · intro u z h fr out
      let old := s.ops+r.localOps
      let pk := max s.peak r.peak
      let args := [reg 4 d,reg 5 k,reg 6 i,reg 7 n]
      let frozen := SlideSweepFrame.fixed l B++[reg 8 0,field f 12 old,field f 13 pk,field f 14 (l.desc+5*s.calls.length+5),
        field f 15 (l.data+SlidePort.wordsUsed s.calls+n+2*(m*n)),field f 16 (s.calls.length+1),change (tables l).p r.out]
      have actual : SlideMemory.Known (args++frozen) z := by
        apply Journal.read (Journal.record (j := Journal.entry (SlideSweepFrame.staged l B U s i n)) (fun _ mem => known_of_mem h.1 mem) fr out.1)
        slide_read_sources
        all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
        all_goals dsimp only [a,f,w] at *; sweep_move_bounds l
      obtain ⟨regs,stored⟩ := (known_append _ _ _).mp actual
      have output : SlideMemory.Known (payload l B r.out (s.afterRun r)) z := by
        simpa only [payload,Ledger.afterRun,frozen,old,pk,f,length,amount,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using stored
      exact ⟨⟨⟨⟨output,out.2⟩,(scalar_holds ..).mp regs.1,(scalar_holds ..).mp regs.2.1⟩,
        (scalar_holds ..).mp regs.2.2.1⟩,(scalar_holds ..).mp regs.2.2.2.1⟩
  apply recoverPaid (SlideSweepFrame.moveV2 o provider (hi := hi) providers l B U s top i n bounds hn hit)
  intro u hu
  obtain ⟨v₀,a₀,stage,_,_,st⟩ := sweepStageP win l B U s top i n hit.left (by tour_arena_bounds l) iw (hn.trans_lt dw) u hu
  obtain ⟨z,b,body,_,_,_⟩ := go v₀ st
  exact ⟨z,a₀+(b+0),SlideLink.steps putArgs _ (stage.seq (body.seq (Steps.skip win z)))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
