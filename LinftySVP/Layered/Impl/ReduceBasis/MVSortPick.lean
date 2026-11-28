import LinftySVP.Layered.Impl.ReduceBasis.MVSortCompare

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 6000

def Head (m : Memory) (p i stop : ℕ) : Option Key → Prop
  | none => i=stop
  | some x => i<stop ∧ Record m (atRecord p i) x
def chooseLeft : Option Key → Option Key → Bool
  | none,_ => false
  | some _,none => true
  | some x,some y => order x y
def selected (x y : Option Key) := if chooseLeft x y then x.getD (0,0) else y.getD (0,0)
def choose := ifLT left middle (ifLT right finish compete copyL) copyR

theorem Head.bank {m v p i stop x D} (h : Head m p i stop x) (ph : 257<p) (f : SameOutside D m v) (small : D⊆Finset.Ico 10 257) :
    Head v p i stop x := by
  cases x with
  | none => exact h
  | some x => exact ⟨h.1,h.2.bank (by dsimp [atRecord]; omega) f small⟩

theorem choose_path {m p l r q x y} (h : Cursors m p l r q) (ph : 257<p) (qh : 257<q)
    (mid endAt : ℕ) (midR : m middle.val=(mid : ℤ)) (endR : m finish.val=(endAt : ℤ))
    (lhead : Head m p l mid x) (rhead : Head m p r endAt y) (nonempty : x≠none ∨ y≠none)
    (sepL : x≠none → atRecord p l+3≤q ∨ q+3≤atRecord p l)
    (sepR : y≠none → atRecord p r+3≤q ∨ q+3≤atRecord p r) :
    let side := chooseLeft x y
    ∃ u, Physical choose m u ∧ SameOutside (choiceWrites q) m u ∧ Merged u q (nextLeft side l) (nextRight side r) (selected x y) := by
  intro side
  have flagW : 47∈choiceWrites q := Finset.mem_union_left _ (by decide)
  have ctlW : ctl∈choiceWrites q := Finset.mem_union_left _ (by decide)
  apply ifLT_path h.l midR flagW ctlW (fun _ v => v.reset qh)
  · intro lt a ma
    have ha := h.keep ma (by decide)
    apply ifLT_path ha.r ((ma _ (by decide)).trans endR) flagW ctlW (fun _ v => v.reset qh)
    · intro rt b ab
      have mb := ma.trans ab
      have hb := h.keep mb (by decide)
      cases x with
      | none => change l=mid at lhead; omega
      | some x =>
        cases y with
        | none => change r=endAt at rhead; omega
        | some y =>
          have args := compete_path hb ph qh (lhead.2.bank (by dsimp [atRecord]; omega) mb (by decide))
            (rhead.2.bank (by dsimp [atRecord]; omega) mb (by decide)) (sepL (by simp)) (sepR (by simp))
          cases hc : order x y <;> simpa [side,chooseLeft,selected,hc] using args
    · intro rt b ab
      have mb := ma.trans ab
      cases x with
      | none => change l=mid at lhead; omega
      | some x =>
        cases y with
        | some y => have := rhead.1; omega
        | none =>
          have v := lhead.2.bank (by dsimp [atRecord]; omega) mb (by decide)
          exact side_copy true (h.keep mb (by decide)) ph qh v (sepL (by simp))
  · intro notLeft a ma
    cases x with
    | some x => have := lhead.1; omega
    | none =>
      cases y with
      | none => simp at nonempty
      | some y =>
        have v := rhead.2.bank (by dsimp [atRecord]; omega) ma (by decide)
        exact side_copy false (h.keep ma (by decide)) ph qh v (sepR (by simp))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
