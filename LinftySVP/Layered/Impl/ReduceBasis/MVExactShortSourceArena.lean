import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelAccess
import LinftySVP.Layered.Impl.ReduceBasis.SlideInstallPageV2

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
open Algorithm Structured Kit ArrayKernel C5 SlideShort
open SlideVisitV2 (ceiling innerTop primalTop dualTop moveTop chosenTop)

private theorem historyTop {m d} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (s : SlideOracleV2.BasicResources) (p : ℕ) :
    ceiling (SlideOracleV2.basicProvider s) (slide (@basicMV) D (half d)).calls p ≤
      p+64*2^(half d)*(m+d+2)^2 := by
  apply List.max_le_of_forall_le
  intro _ member
  obtain ⟨q,occurs,rfl⟩ := List.mem_map.mp member
  have hit : q∈(shortVia (@basicMV) D (half d)).calls := by
    rw [SlideShort.model]; exact List.mem_append_left _ occurs
  obtain ⟨rows,col,_⟩ := short_query_shape D large ad q hit
  apply (SlideOracleV2.basic_heap_bound ..).trans
  rw [rows]
  gcongr
  exact col.trans ((SlideOracleV2.half_range large).2.2)

private theorem primalArea {m n N qs} (g : SlidePrimal.Layout m n qs) (h : ℕ → ℕ) (hm : m≤N) (hn : n≤N) :
    primalTop h g ≤ max (h g.cp) (g.cp+96+42*(N+2)^2) := by
  have buffers : g.child.work ≤ g.cp+96+12*(N+2)^2 := SlideInstall.buffers_le (g.cp+96) hm hn
  have endAt := SlideInstall.ceiling_le g.child.work hm hn
  have room : 2*(m*n) ≤ 42*(N+2)^2 := by nlinarith
  unfold primalTop
  apply max_le ((by omega : g.cp+96≤g.cp+96+42*(N+2)^2).trans (le_max_right ..))
  exact max_le (by omega) (max_le (le_max_left ..) (by omega))

private theorem layoutMove {m d k n qs past} (l : Layout m d k qs) (g : SlideMove.Layout m d n past)
    (b : Bool) (start : g.fp=if b then SlideArena.sweepFp l else SlideArena.moveFp l) (hn : n≤d)
    (h : ℕ → ℕ) (extra : ℕ) (bound : ∀ p, h p ≤ p+extra) :
    moveTop h g b ≤ max (l.work+672+100*(m+d+2)^2+extra) (l.work+900+180*(m+d+2)^2) := by
  let N := m+d
  have hm : m≤N := by dsimp [N]; omega
  have hd : d≤N := by dsimp [N]; omega
  have hx := hn.trans hd
  have md := Nat.mul_le_mul hm hd
  have mn := Nat.mul_le_mul hm hx
  have ds := Nat.mul_le_mul hd hd
  have ns := Nat.mul_le_mul hx hx
  have regs := SlideInstall.lllEnd g.work hm hd
  have regs' := SlideInstall.lllEnd g.work hd hd
  have block := SlideInstall.blockEnd g.work hm hd hx
  have rev := SlideInstall.lllEnd (SlideDualMove.work g.child) hm hx
  have rev' := SlideInstall.lllEnd (SlideDualMove.work g.child) hx hx
  have first := primalArea g.child h hm hx
  have second := primalArea (SlideDualMove.child g.child) h hm hx
  have p := bound g.child.cp
  have p' := bound (SlideDualMove.child g.child).cp
  let A := l.work+672+100*(m+d+2)^2+extra
  let B := l.work+900+180*(m+d+2)^2
  have fp : g.fp ≤ SlideArena.moveFp l := by rw [start]; cases b <;> simp [SlideArena.moveFp]
  have offsets : (SlideDualMove.child g.child).cp ≤ l.work+672+100*(m+d+2)^2 ∧
      (SlideDualMove.child g.child).cp+96+42*(m+d+2)^2 ≤ B := by
    simp only [B,SlideMove.Layout.child,SlideMove.Layout.work,SlideMove.Layout.wp,SlideMove.Layout.vp,
      SlideMove.Layout.ap,SlideMove.Layout.cp,SlidePrimal.Layout.cp,SlideDualMove.child,SlideDualMove.work,
      SlideDualMove.UVpos,SlideDualMove.Wpos,SlideDualMove.Cpos,SlideDualMove.Vpos,SlideDualMove.Upos,
      SlideDualMove.Dpos,SlideArena.moveFp,SlideArena.sweepFp,SlideArena.tables,SlideTour.Tables.work,
      SlideTour.Tables.right,SlideTour.Tables.left,SlideTour.Tables.y,SlideTour.Tables.x,SlideTour.Tables.q,
      SlideInner.loopWork,SlideInner.loopFp] at fp ⊢
    dsimp only [N] at md mn ds ns
    constructor <;> nlinarith
  have rise : g.work ≤ g.child.cp ∧ g.child.cp ≤ SlideDualMove.work g.child ∧
      SlideDualMove.work g.child ≤ (SlideDualMove.child g.child).cp := by
    simp only [SlideMove.Layout.child,SlidePrimal.Layout.cp,SlideDualMove.child,SlideDualMove.work,
      SlideDualMove.UVpos,SlideDualMove.Wpos,SlideDualMove.Cpos,SlideDualMove.Vpos,
      SlideDualMove.Upos,SlideDualMove.Dpos]
    omega
  have highFirst : h g.child.cp ≤ A := p.trans (Nat.add_le_add_right (rise.2.1.trans (rise.2.2.trans offsets.1)) extra)
  have highLast : h (SlideDualMove.child g.child).cp ≤ A := p'.trans (Nat.add_le_add_right offsets.1 extra)
  dsimp only [N] at first second regs regs' block rev rev'
  have f : primalTop h g.child ≤ max A B := first.trans (max_le_max highFirst (by change _ ≤ B; omega))
  have z : primalTop h (SlideDualMove.child g.child) ≤ max A B := second.trans (max_le_max highLast offsets.2)
  have num {a : ℕ} (ha : a ≤ B) : a ≤ max A B := ha.trans (le_max_right ..)
  unfold moveTop
  apply max_le (num (by omega))
  apply max_le _ (max_le (num (by omega)) (max_le (num (by omega)) (num (by omega))))
  cases b with
  | false => exact f
  | true => exact max_le (num (by omega)) (max_le z (max_le (num (by omega)) (num (by omega))))

/-- The uniform semantic slide frame, including all hypothetical placements in its finite
height maximum, fits the old writable interval even when the fuel window is larger. -/
theorem calledAreaTop {m d} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (s : SlideOracleV2.BasicResources) (child : ℕ) (high : 257<child) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    max (innerTop (SlideOracleV2.basicProvider s) l) (l.work+96) ≤ (shortBudget child D).top := by
  intro l
  let x := m+d+2
  let k := half d
  let extra := 64*2^k*x^2
  let h := ceiling (SlideOracleV2.basicProvider s) (slide (@basicMV) D k).calls
  let top := (shortBudget child D).top
  have room : l.work+672+100*x^2+extra ≤ top := short_layout_room D child high ad
  have hk : 2 ≤ k := (SlideOracleV2.half_range large).1.trans ((SlideOracleV2.half_range large).2.1)
  have pow : 4 ≤ 2^k := (Nat.pow_le_pow_right (by decide : 0<2) hk)
  have grow : 256*x^2 ≤ extra := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 pow)
  have sq : 4≤x^2 := Nat.pow_le_pow_left (by dsimp [x]; omega : 2≤x) 2
  have num : l.work+900+180*x^2≤top := by omega
  have upper (n : ℕ) (hn : n≤d) (b : Bool) :
      SlideVisitV2.height h m d n (if b then SlideArena.sweepFp l else SlideArena.moveFp l) b ≤ top := by
    classical
    generalize pEq : (if b then SlideArena.sweepFp l else SlideArena.moveFp l) = p
    unfold SlideVisitV2.height
    dsimp only
    split
    · rename_i yes
      exact (layoutMove l (Classical.choice yes).val.2 b ((Classical.choice yes).property.trans pEq.symm) hn h extra
        (historyTop D large ad s)).trans (max_le room num)
    · exact Nat.zero_le _
  have frames : SlideArena.moveFp l+96 ≤ top ∧ SlideTour.ceiling (SlideArena.tables l) ≤ top ∧
      SlideInner.loopWork l ≤ top ∧ Gram.limit (l.work+96) m d ≤ top := by
    simp only [SlideArena.moveFp,SlideArena.sweepFp,SlideTour.ceiling,SlideArena.tables,
      SlideTour.Tables.work,SlideTour.Tables.right,SlideTour.Tables.left,SlideTour.Tables.y,
      SlideTour.Tables.x,SlideTour.Tables.q,SlideInner.loopWork,SlideInner.loopFp,
      LLL.limit,LLL.cacheBase,LLL.vBase,LLL.uBase,SizePass.limit,SizePass.baseR,SizePass.baseU,SizePass.baseC,
      Gram.limit,Gram.baseT,Gram.baseQ,Gram.baseV,Gram.baseS,Gram.baseG,max_le_iff]
    dsimp only [x] at num
    repeat' apply And.intro
    all_goals nlinarith
  change max (max _ (max _ (max _ (max _ _)))) _ ≤ top
  refine max_le (max_le frames.2.2.1 (max_le frames.2.2.2 (max_le frames.1 (max_le frames.2.1 ?_)))) (by omega)
  apply Finset.sup_le
  intro n hn
  exact max_le (upper n (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hn)) true)
    (upper n (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hn)) false)

theorem suffixAreaTop {m d} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (s : SlideOracleV2.BasicResources) (child : ℕ) (high : 257<child) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    SlideSelectedV2.outerLimit (@basicMV) (SlideOracleV2.basicProvider s) l D ≤ (shortBudget child D).top := by
  intro l
  have room : l.work+672+100*(m+d+2)^2+64*2^(half d)*(m+d+2)^2 ≤ _ := short_layout_room D child high ad
  have hm : m ≤ m+d := by omega
  have hd : d ≤ m+d := by omega
  have hk := (SlideOracleV2.half_range large).2.2
  have a := SlideInstall.lllEnd l.work hm hd
  have b := SlideInstall.blockEnd l.work hm hd (hk.trans hd)
  have c := SlideOracleV2.basic_heap_bound l.work m (half d)
  have extra : 64*2^(half d)*(m+half d+2)^2 ≤ 64*2^(half d)*(m+d+2)^2 := by gcongr
  have mul := Nat.mul_le_mul hm (hk.trans hd)
  have small : 2*(m*half d) ≤ 100*(m+d+2)^2 := by nlinarith
  change max (LLL.limit l.work m d) (max (SlideBlock.limit l.work m d (half d))
    (max (l.work+2*(m*half d)) (Mapped.basicArea l.work m (half d)).hi)) ≤ _
  exact max_le (by omega) (max_le (by omega) (max_le (by omega) (c.trans (by omega))))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact.ShortBank
