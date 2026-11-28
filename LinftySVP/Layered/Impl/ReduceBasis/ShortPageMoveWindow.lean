import LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveProject

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory
open FasterSVP.GDD26 Preprocessing C5.Widths
open private C5.SlideState C5.columnBound_mono from LinftySVP.Layered.Proofs.C5.Cost
open private ShortPage.fee_word from LinftySVP.Layered.Impl.ReduceBasis.ShortPageSelectedAsk

private theorem dimension_room {p n top : ℕ} (h : p+100*(n+2)^2 ≤ top) :
    n < top ∧ 2*n ≤ top := by constructor <;> nlinarith only [h]

private theorem move_limits {m d n N : ℕ} (p : ℕ) (hm : m≤N) (hd : d≤N) (hn : n≤N) :
    LLL.limit p m d < p+100*(N+2)^2 ∧ SlideBlock.limit p m d n < p+100*(N+2)^2 := by
  simp only [LLL.limit,LLL.cacheBase,LLL.vBase,LLL.uBase,SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC,
    Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG,SlideBlock.limit,SlideBlock.target]
  constructor <;> nlinarith

private theorem move_offset {m d k hist} (l : SlideShort.Layout m d k hist) (past : List Query)
    (r : ℕ) (dual : Bool) (room : SlideArena.OneRoom l past r) :
    (SlideArena.moveLayout l past r dual room).work ≤ queryBase l past r dual room := by
  let v := SlideArena.moveLayout l past r dual room
  change v.work ≤ if dual then (SlideDualMove.child v.child).ask.work else v.child.ask.work
  cases dual <;> simp only [Bool.false_eq_true,ite_false,ite_true,SlidePrimal.Layout.ask,SlidePrimal.Layout.cp,
    SlideDualMove.child,SlideDualMove.work,SlideDualMove.UVpos,SlideDualMove.Wpos,SlideDualMove.Cpos,
    SlideDualMove.Vpos,SlideDualMove.Upos,SlideDualMove.Dpos,SlideMove.Layout.child] <;> omega

private theorem height_le {x s d : ℕ} (hx : 2 ≤ x) (ws : s ≤ x^462) (hd : d ≤ x) :
    2*s+(6*s*d+2)*((d+3)*(2*d+1)) ≤ x^482 := by c5_matrix_bound hx

private theorem move_state_widths {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (k : ℕ) (U : Change (a.n-j.val)) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let d := a.n-j.val
    let height := 2*width B+(SlideInner.bitsOfVolume B k+1)*((d+3)*(2*d+1))
    C5.SlideState B U height →
      width (applyChange B U) ≤ (scale a)^530 ∧ width (intMatrixRat U) ≤ (scale a)^530 := by
  intro B d height state
  let x := scale a
  have hx := two a
  have hm := dimension a
  have hd : d ≤ x := (Nat.sub_le ..).trans hm
  have wb : width B ≤ x^462 := projected_power reach j
  have rank : FullColRank B := projected_rank reach j
  obtain ⟨p,_,eq,cap⟩ := SlideVolume.prefixInteger B rank (Nat.sub_le d k)
  have hf : SlideInner.bitsOfVolume B k+1 ≤ 6*width B*d+2 := by
    change p ≤ 2^(6*width B*d) at cap
    have size : p.size ≤ 6*width B*d+1 := Nat.size_le.mpr (cap.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _)))
    unfold SlideInner.bitsOfVolume; rw [eq,Rat.num_natCast,Int.natAbs_natCast]; omega
  have cost : height ≤ x^482 := by
    calc
      _ ≤ 2*width B+(6*width B*d+2)*((d+3)*(2*d+1)) := by dsimp only [height]; gcongr
      _ ≤ _ := height_le hx wb hd
  exact change_power (i := 462) (j := 482) hx B rank U hm hd wb (C5.columnBound_mono state.2 cost)

/-- The selected primal or dual move's actual beforeTexts: multiplied plane,
projected block, four measurements and debit, retaining all earlier records. -/
theorem move_project_page {a : Input} {A : RationalBasis a.n} (reach : Top.ReachableRequest a A)
    (j : Fin a.n) (large : 64 ≤ a.n-j.val) (fp : ℕ) (high : 257<fp) (past : List Query)
    (i r : ℕ) (dual : Bool) (inside : i+r ≤ a.n-j.val) (U : Change (a.n-j.val)) :
    let B := Top.projectedBlock (rounds A j.val).out j
    let d := a.n-j.val
    let k := blockLength d
    let outer := SlideShort.canonical (@exactMV) (SlideOracleV2.shortArgs B k) fp high
    C5.SlideState B U (2*width B+(SlideInner.bitsOfVolume B k+1)*((d+3)*(2*d+1))) →
    ∀ room : SlideArena.OneRoom outer past r, let l := SlideArena.moveLayout outer past r dual room
    ∀ w, (Placements.pageBudget a fp 0).fits w → ∃ f, Top.PFrag w (seqs SlideMove.beforeTexts) (SlideMove.beforeArea l)
      (fun u => SlideMemory.Known (SlideMove.initial l B U i dual) u ∧ SlideDurable.Packed u past l.desc l.data)
      (fun v => SlideMemory.Known (SlideMove.before l B U i dual) v ∧ SlideDurable.Packed v past l.desc l.data) f := by
  intro B d k outer state room l w fit
  let C := applyChange B U
  let M := C5.block C i r
  let x := scale a
  have hx := two a
  have hm := dimension a
  have dn : d ≤ a.n := Nat.sub_le ..
  have rn : r ≤ a.n := by dsimp only [d] at dn; omega
  have hd : d ≤ x := dn.trans hm
  have original : width B ≤ x^462 := projected_power reach j
  obtain ⟨wc,wu⟩ := move_state_widths reach j k U state
  have rank : FullColRank C := fullColRank_mul_intMatrix B (projected_rank reach j) U state.1
  have arg : SlideMove.widthArg B C M U ≤ x^590 := by
    change width B+width C+width M+width (intMatrixRat U) ≤ _
    exact raise hx (C5.Widths.add hx (C5.Widths.add hx (C5.Widths.add hx original wc) (block_power hx C rank hm hd wc i r inside)) wu) (by decide)
  have cost := ShortPage.fee_word (a := a) _ (raise hx arg (by decide))
  let N := a.n+a.S+2
  have Nx : 2 ≤ N := by dsimp [N]; omega
  have hn : a.n ≤ N := by dsimp [N]; omega
  have p0 := (move_offset outer past r dual room).trans (query_offset reach j large fp high past r dual rn room)
  have extra : 100*(a.n+2)^2 ≤ N^1901 := by c5_matrix_bound Nx
  have cap := (nested_room_degree a.n a.S fp l.work _ 1901 (by decide) p0
    (extra.trans (Nat.le_mul_of_pos_left _ (by positivity : 0<3^a.n)))).trans fit.1
  obtain ⟨lll,blk⟩ := move_limits l.work le_rfl dn rn
  change l.work+100*(a.n+2)^2 ≤ w.hi at cap
  obtain ⟨mw,dbl⟩ := dimension_room cap
  have ww := std_in_page fit
  have gs := gram_widths_std C le_rfl dn (by decide : 530+56 ≤ 1536) wc
  exact moveProjectP w l B U i dual (show 0 < a.n-j.val by omega) mw (by omega) inside (by omega)
    (lll.trans_le cap) (blk.trans_le cap) (x^530) (entry_of_width B (raise hx original (by decide)))
    (entry_of_width (intMatrixRat U) wu) ((C5.Widths.std (a := a) (k := 530) le_rfl (by decide)).trans ww)
    ((C5.Widths.std (dot_power hx hd (le_refl (x^530))) (by decide)).trans ww)
    (entry_of_width _ ((C5.Widths.std wc (by decide)).trans ww)) rank
    ⟨gs.one,gs.le.trans ww,gs.bin.trans ww,gs.dot.trans ww,gs.rnd.trans ww⟩
    ((C5.Widths.std arg (by decide)).trans ww) (cost.trans ww)

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
