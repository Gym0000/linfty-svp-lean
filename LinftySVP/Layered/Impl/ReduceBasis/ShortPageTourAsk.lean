import LinftySVP.Layered.Impl.ReduceBasis.ShortPagePackage
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSelectedAsk
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageOneTour

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open private SlidePrimalV2.askKernel from LinftySVP.Layered.Impl.ReduceBasis.SlideChosenPrimalV2

/-- This frame is used for the primal calculation, including the primal calculation
on the reversed dual inside a dual move. Its scratch base is the physical oracle cursor. -/
def primalFrame {m d k hist} (l : SlideShort.Layout m d k hist) (past : List Query)
    (r : ℕ) (dual : Bool) (room : SlideArena.OneRoom l past r) : SlidePrimal.Layout m r past :=
  let c := (SlideArena.moveLayout l past r dual room).child
  if dual then SlideDualMove.child c else c

theorem primalFrame_work {m d k hist} (l : SlideShort.Layout m d k hist) (past : List Query)
    (r : ℕ) (dual : Bool) (room : SlideArena.OneRoom l past r) :
    (primalFrame l past r dual room).cp=queryBase l past r dual room := by cases dual <;> rfl

theorem nested_query_mem {m d k r} {B : Mat m d} {past : List Query} {H : Mat m r}
    (visit : SlideArena.Prefix (past++[SlideHistory.record (@exactMV) H]) (C5.slide (@exactMV) B k).calls) :
    SlideHistory.record (@exactMV) H ∈ (shortVia (@exactMV) B k).calls := by
  rw [SlideShort.model]
  apply List.mem_append_left
  obtain ⟨rest,eq⟩ := visit
  rw [←eq]; simp

/-- Real child entry, oracle, copyback and history commit at this occurrence. -/
theorem nested_ask_page {s : SlideOracleV2.Interface (@exactMV)} {a : Input} {A : RationalBasis a.n}
    (reach : Top.ReachableRequest a A) (j : Fin a.n) (large : 64≤a.n-j.val) (fp : ℕ) (high : 257<fp) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let k := blockLength (a.n-j.val)
    let l := SlideShort.canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    Placements.NestedCallsFit₂ s a B k fp high →
    ∀ (past : List Query) {r} (H : Mat a.n r) (dual : Bool)
      (visit : SlideArena.Prefix (past++[SlideHistory.record (@exactMV) H]) (C5.slide (@exactMV) B k).calls),
    let c := primalFrame l past r dual (SlideArena.room l past visit)
    ∀ w, (Placements.pageBudget a fp 0).fits w →
    Top.PFrag w (seqs [SlideCalls.enterNested,SlideAskV2.ask s 0 1 2 18]) (SlidePrimalV2.writeArea s c H)
      (SlidePrimal.entry c H)
      (fun v => Known (SlidePrimal.afterAsk (@exactMV) H c) v ∧
        SlideDurable.Packed v (past++[SlideHistory.record (@exactMV) H]) c.desc c.data)
      (26+((C5.query (@exactMV) H).work+SlideOracleV2.extra H+SlideAsk.overhead H (exactMV H).out)+0) := by
  intro B k l nested past r H dual visit c w fit
  let Q := SlideHistory.record (@exactMV) H
  have occurs := nested_query_mem visit
  have ad := short_queries_admissible reach j large Q occurs
  have qr := all_query_widths reach j large Q occurs
  have hr : r≤a.n := qr.2.1
  have cursor := primalFrame_work l past r dual (SlideArena.room l past visit)
  change c.cp=_ at cursor
  have child : ChildFits s a fp c.ask.work H := by
    change ChildFits s a fp c.cp H
    rw [cursor]; exact nested past H dual visit
  have offset := query_offset reach j large fp high past r dual hr (SlideArena.room l past visit)
  rw [←cursor] at offset
  let X := a.n+a.S+2
  have hx : 2≤X := by dsimp [X]; omega
  have hm : a.n≤X := by dsimp [X]; omega
  have rd : r≤X := hr.trans hm
  have cost : 2*(a.n*r)+1 ≤ X^1901 := by
    calc
      _ ≤ 2*(X*X)+1 := by gcongr
      _ ≤ _ := by c5_matrix_bound hx
  have lim := (nested_room_degree a.n a.S fp c.cp _ 1901 (by decide) offset
    (cost.trans (Nat.le_mul_of_pos_left _ (by positivity : 0<3^a.n)))).trans fit.1
  change c.cp+(2*(a.n*r)+1) ≤ w.hi at lim
  have nr : a.n ≤ a.n*r := Nat.le_mul_of_pos_right _ (ad.positive)
  obtain ⟨bw,zw,qw⟩ := selected_call_words reach j large Q occurs
  let q := C5.query (@exactMV) H
  change q.work.size ≤ stdWidth a+1 at qw
  have env := fit.2
  change stdWidth a + addressBits (fp+page a.n a.S)+2 ≤ (w.env 0).width at env
  have work : q.work.size ≤ (w.env 0).width := by omega
  have ops := (Nat.size_le_size (show q.localOps ≤ q.work from Nat.le_add_right ..)).trans work
  have peak := (Nat.size_le_size (Top.FillPeak.queryGood _ H (Top.FillPeak.exactGood H))).trans work
  have lo : LowFits w SlideShort.low := ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  obtain ⟨f,ask⟩ := askP s w a fp fit c.ask H ad child SlideShort.low 0 1 2 18 0 0 past.length
    (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (show c.cp+2*(a.n*r)<w.hi by omega) (by primal_layout c) lo work
    (by simpa only [Nat.zero_add] using ops) (by simpa only [Nat.zero_max] using peak)
    (bw.trans (std_in_page fit)) (zw.trans (std_in_page fit))
  apply recoverPaid (SlidePrimalV2.askKernel (@exactMV) s H c ad)
  intro u hu
  obtain ⟨v,i,first,_,fr,out⟩ := nestedStartP w c.fp (by primal_layout c) (by primal_layout c) u ⟨hu.1.1,trivial⟩
  let src := [reg 3 c.fp,field c.fp 14 c.rp,field c.fp 15 c.zp,field c.fp 16 past.length]++SlidePrimal.fixed c H
  have pre : Known (SlideAsk.inputs c.ask H SlideShort.low 0 1 2 0 0 past.length) v := by
    apply Journal.read (Journal.record (j := Journal.entry src) (fun _ hit => known_of_mem hu.1 hit) fr out)
    slide_read_sources
    all_goals first | apply (park_scalar ..).mpr | (apply park_plane; intro _ _ _)
    all_goals primal_v2_bounds c
  obtain ⟨z,t,step,_,_,_⟩ := ask v pre
  exact ⟨z,i+(t+0),first.seq (step.seq (Steps.skip w z))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
