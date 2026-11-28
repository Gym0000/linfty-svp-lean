import LinftySVP.Layered.Impl.ReduceBasis.UniformPreparedSortCompare

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Sorting
open Algorithm Structured Kit ArrayKernel C5 MV
open MV.Sort (Cursors Record Head atRecord left right middle finish chooseRegs)
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def HeadOK (W X : ℕ) (o : Option Sort.Key) : Prop := ∀ v∈o, KeyOK W X v

theorem chooseRun {w : Window} {m : Memory} {p dst n l r q mid endAt T X W : ℕ} {x y : Option Sort.Key}
    (room : Room p dst n T X W) (h : Cursors m p l r q) (qh : 257<q) (qEnd : q+3≤T)
    (midR : m middle.val=(mid:ℤ)) (endR : m finish.val=(endAt:ℤ)) (la : Head m p l mid x) (ra : Head m p r endAt y)
    (nonempty : x≠none ∨ y≠none) (mLim : mid≤n) (rLim : endAt≤n) (xs : HeadOK W X x) (ys : HeadOK W X y)
    (sepL : x≠none → atRecord p l+3≤q ∨ q+3≤atRecord p l) (sepR : y≠none → atRecord p r+3≤q ∨ q+3≤atRecord p r)
    (top : T≤w.hi) (wide : X≤(w.env 0).width) : ∃ u k, Steps w Sort.choose m u k := by
  have ph := room.layout.sourceHigh
  have srcEnd := room.source
  have cap : 257≤w.hi := by omega
  have wk := room.words
  have wl : W≤X := by omega
  have lh : l ≤ mid := by cases x with | none => exact la.le | some _ => exact la.1.le
  have rh : r ≤ endAt := by cases y with | none => exact ra.le | some _ => exact ra.1.le
  have endL (lt : l < mid) : atRecord p l+3≤T := by dsimp [atRecord]; omega
  have endR' (lt : r < endAt) : atRecord p r+3≤T := by dsimp [atRecord]; omega
  apply ifLTCases left middle l mid T X _ _ h.l midR (by omega) (by omega) room.address cap wide
  · intro lt a ma
    have ha := h.keep ma (by decide)
    apply ifLTCases right finish r endAt T X _ _ ha.r ((ma _ (by decide)).trans endR) (by omega) (by omega) room.address cap wide
    · intro rt b ab
      have mb := ma.trans ab
      cases x with
      | none => change l=mid at la; omega
      | some x =>
        cases y with
        | none => change r=endAt at ra; omega
        | some y =>
          exact competeRun (h.keep mb (by decide)) ph qh qEnd (endL lt) (endR' rt) room.address room.words
            (xs x (by simp)) (ys y (by simp)) (la.2.bank (by dsimp [atRecord]; omega) mb (by decide))
            (ra.2.bank (by dsimp [atRecord]; omega) mb (by decide)) (sepL (by simp)) (sepR (by simp)) top wide
    · intro _ b ab
      cases x with
      | none => change l=mid at la; omega
      | some x =>
        let mb := ma.trans ab
        exact sideRun true (h.keep mb (by decide)) ph qh qEnd (endL lt) room.address wl (xs x (by simp))
          (la.2.bank (by dsimp [atRecord]; omega) mb (by decide)) (sepL (by simp)) top wide
  · intro off a ma
    cases x with
    | some x => have := la.1; omega
    | none =>
      cases y with
      | none => simp at nonempty
      | some y =>
        exact sideRun false (h.keep ma (by decide)) ph qh qEnd (endR' ra.1) room.address wl (ys y (by simp))
          (ra.2.bank (by dsimp [atRecord]; omega) ma (by decide)) (sepR (by simp)) top wide

theorem mergeOneRun {w : Window} {m : Memory} {p q n l r mid hi pos k T X W : ℕ} {x y : Option Sort.Key}
    (room : Room p q n T X W) (s : Sort.MergeAt m p q l r mid hi pos (k+1)) (srcL : Head m p l mid x)
    (srcR : Head m p r hi y) (present : x≠none ∨ y≠none) (limL : mid≤n) (limR : hi≤n) (limOut : pos<n)
    (fuel : k+1≤n) (xs : HeadOK W X x) (ys : HeadOK W X y) (top : T≤w.hi) (wide : X≤(w.env 0).width) :
    ∃ v j, Steps w Sort.mergeOne m v j := by
  let put := atRecord q pos
  have high : 257<put := by dsimp [put,atRecord]; have := room.layout.destHigh; omega
  have full := room.dest
  have endAt : put+3≤T := by dsimp [put,atRecord]; omega
  obtain ⟨a,i,prep,_,ma,ptr⟩ := recordAddressIn Sort.wp Sort.dst Sort.cursor q pos T X (by decide) (by decide)
    (by omega) (by omega : put≤T) room.address w ⟨top,wide⟩ m ⟨s.dst,s.cursor⟩
  have cur : Cursors a p l r put := ⟨(ma _ (by decide)).trans s.src,(ma _ (by decide)).trans s.left,
    (ma _ (by decide)).trans s.right,ptr,local_literals (ma.mono (by decide : ({48,Sort.wp.val}:Finset ℕ)⊆locals 224)) s.literals⟩
  have sepL (ok : x≠none) : atRecord p l+3≤put ∨ put+3≤atRecord p l := by
    cases x with | none => contradiction | some z => exact room.layout.records (srcL.1.trans_le limL) limOut
  have sepR (ok : y≠none) : atRecord p r+3≤put ∨ put+3≤atRecord p r := by
    cases y with | none => contradiction | some z => exact room.layout.records (srcR.1.trans_le limR) limOut
  have la := srcL.bank room.layout.sourceHigh ma (by decide)
  have ra := srcR.bank room.layout.sourceHigh ma (by decide)
  obtain ⟨v,j,ch⟩ := chooseRun room cur high endAt ((ma _ (by decide)).trans s.middle) ((ma _ (by decide)).trans s.last)
    la ra present limL limR xs ys sepL sepR top wide
  obtain ⟨v',ref,av,_⟩ := Sort.choose_path cur room.layout.sourceHigh high mid hi ((ma _ (by decide)).trans s.middle)
    ((ma _ (by decide)).trans s.last) la ra present sepL sepR
  obtain rfl : v=v' := ref.memory ch
  have reg (r : R) (free : r.val∉chooseRegs) := av r.val (by have := r.isLt; simp [Sort.choiceWrites,free]; omega)
  have posV : v 219=(pos:ℤ) := (reg Sort.cursor (by decide)).trans ((ma _ (by decide)).trans s.cursor)
  have leftV : v 220=((k+1:ℕ):ℤ) := (reg Sort.countLeft (by decide)).trans ((ma _ (by decide)).trans s.length)
  have oneV : v 45 = 1 := (reg 45 (by decide)).trans ((ma _ (by decide)).trans s.literals.2.1)
  let os : Ops := [inc Sort.cursor,dec Sort.countLeft]
  have safe : safeBlock w os v := by
    have lenW : bits ((k:ℤ)+1)≤(w.env 0).width := by simpa only [Nat.cast_add,Nat.cast_one] using word room.address wide (k+1) (by omega)
    simp [os,inc,dec,one,Sort.cursor,Sort.countLeft,safeBlock,safeOp,Named.Op.lower,bank,Op.instruction,Op.eval,memoryAddresses,
      operands,Finsupp.update_apply,posV,leftV,oneV,lenW,show addressBits pos≤_ from word room.address wide pos (by omega),
      show bits (1:ℤ)≤_ from word room.address wide 1 (by omega)] <;> omega
  exact ⟨_,_,prep.seq (ch.seq ((Steps.block os safe).seq (Steps.skip _ _)))⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.UniformPrepared.Sorting
