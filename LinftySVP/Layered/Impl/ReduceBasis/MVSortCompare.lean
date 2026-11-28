import LinftySVP.Layered.Impl.ReduceBasis.MVSortSide

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 6000

theorem compete_path {m p l r q x y} (h : Cursors m p l r q) (ph : 257<p) (qh : 257<q)
    (xr : Record m (atRecord p l) x) (yr : Record m (atRecord p r) y)
    (ls : atRecord p l+3≤q ∨ q+3≤atRecord p l) (rs : atRecord p r+3≤q ∨ q+3≤atRecord p r) :
    let b := order x y
    ∃ u, Physical compete m u ∧ SameOutside (choiceWrites q) m u ∧
      Merged u q (nextLeft b l) (nextRight b r) (if b then x else y) := by
  intro choice
  obtain ⟨a,al,ma,lpA⟩ := address_path lp src left m p l h.source h.l (by decide) (by decide)
  have ha := h.keep ma (by decide)
  obtain ⟨b,ar,ab,rpB⟩ := address_path rp src right a p r ha.source ha.r (by decide) (by decide)
  let X : Finset ℕ := {48,221,222}
  have mb : SameOutside X m b := (ma.mono (by decide)).trans (ab.mono (by decide))
  have hb := h.keep mb (by decide)
  have bx := xr.bank (by dsimp [atRecord]; omega) mb (by decide)
  have by' := yr.bank (by dsimp [atRecord]; omega) mb (by decide)
  have lpB := (ab lp.val (by decide)).trans lpA
  let os := qread 94 lp++qread 96 rp
  let c := evalBlock os b
  have first := Physical.blockRun os b (by simp [os,qread,Named.Op.lower])
  obtain ⟨f₁,q₁⟩ := fetch_score 94 lp b _ x.1 (by dsimp [atRecord]; omega) (by decide) lpB (by decide) (by decide) hb.constants.2.1 bx.value
  obtain ⟨f₂,q₂⟩ := fetch_score 96 rp _ _ y.1 (by dsimp [atRecord]; omega) (by decide) ((f₁ _ (by decide)).trans rpB)
    (by decide) (by decide) ((f₁ 45 (by decide)).trans hb.constants.2.1) (keepPair f₁ (by simp [atRecord]; omega) (by simp [atRecord]; omega) by'.value)
  let T : Finset ℕ := {48,94,95,96,97}
  have bc : SameOutside T b c := by
    rw [show c=evalBlock (qread 96 rp) (evalBlock (qread 94 lp) b) from eval_append ..]
    exact (f₁.mono (by decide)).trans (f₂.mono (by decide))
  have qx : Rational.Pair c 94 x.1 := by
    rw [show c=evalBlock (qread 96 rp) (evalBlock (qread 94 lp) b) from eval_append ..]
    exact keepPair f₂ (by decide) (by decide) q₁
  have qy : Rational.Pair c 96 y.1 := by
    rw [show c=evalBlock (qread 96 rp) (evalBlock (qread 94 lp) b) from eval_append ..]
    exact q₂
  let compare : Ops := [.mul addr 96 95,.mul aux 94 97,.sub flag aux addr]
  let e := evalBlock compare c
  obtain ⟨lt,test,ce⟩ := qlt_path (a := 96) (b := 94) qy qx (by decide) (by decide) (by decide) (by decide)
  let F := X∪T∪({47,48,49} : Finset ℕ)
  have me : SameOutside F m e := ((mb.mono (by decide)).trans (bc.mono (by decide))).trans (ce.mono (by decide))
  have he := h.keep me (by decide)
  have frame := me.mono ((show F⊆chooseRegs by decide).trans (Finset.subset_union_left : chooseRegs⊆choiceWrites q))
  by_cases good : x.1≤y.1
  · have off : ¬0 < e flag.val := fun pos => not_lt_of_ge good (lt.mp pos)
    have lpE := (ce lp.val (by decide)).trans ((bc lp.val (by decide)).trans lpB)
    obtain ⟨u,load,eu,post⟩ := side_transfer true he ph qh lpE (xr.bank (by dsimp [atRecord]; omega) me (by decide)) ls
    have go := Physical.no (r := flag) (a := transfer rp right) off load
    have changed := (frame.trans eu).update (Finset.mem_union_left _ (by decide) : ctl∈choiceWrites q) 1
    exact ⟨_,al.seq (ar.seq (first.seq ((test.seq go).seq (Physical.skip _)))),changed,by simpa [choice,order,good] using post.reset qh⟩
  · have on := lt.mpr (lt_of_not_ge good)
    have rpE := (ce rp.val (by decide)).trans ((bc rp.val (by decide)).trans rpB)
    obtain ⟨u,load,eu,post⟩ := side_transfer false he ph qh rpE (yr.bank (by dsimp [atRecord]; omega) me (by decide)) rs
    exact ⟨_,al.seq (ar.seq (first.seq ((test.seq (Physical.yes (r := flag) (b := transfer lp left) on load)).seq (Physical.skip _)))),
      frame.trans eu,by simpa [choice,order,good] using post⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV
open Algorithm Structured Kit C5 ArrayKernel

/-- A comparison may be substituted into a larger proof without exposing
the low subtraction register. Both branch paths return at the same label. -/
theorem ifLT_path {a b : R} {x y : ℤ} {l r : Text} {m : Memory} {D : Finset ℕ} {P : Memory → Prop}
    (left : m a.val=x) (right : m b.val=y) (flagWrite : 47∈D) (control : ctl∈D)
    (closed : ∀ u, P u → P (u.update ctl 1))
    (yes : x<y → ∀ v, SameOutside {47} m v → ∃ u, Physical l v u ∧ SameOutside D v u ∧ P u)
    (no : ¬x<y → ∀ v, SameOutside {47} m v → ∃ u, Physical r v u ∧ SameOutside D v u ∧ P u) :
    ∃ u, Physical (ifLT a b l r) m u ∧ SameOutside D m u ∧ P u := by
  let test : I := .sub flag b a
  let v := (test.lower bank 0).eval m false
  obtain ⟨init, fr⟩ := Physical.atomFrame test m 47
  have ff := fr.mono (Finset.singleton_subset_iff.mpr flagWrite)
  have eq : v flag.val=y-x := by simp [v,test,flag,Named.Op.lower,bank,Op.eval,Finsupp.update_apply,left,right]
  by_cases branch : x<y
  · obtain ⟨u,run,fu,post⟩ := yes branch v fr
    exact ⟨u,init.seq (Physical.yes (r := flag) (by rw [eq]; omega) run),ff.trans fu,post⟩
  · obtain ⟨u,run,fu,post⟩ := no branch v fr
    exact ⟨_,init.seq (Physical.no (r := flag) (by rw [eq]; omega) run),(ff.trans fu).update control 1,closed u post⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV
