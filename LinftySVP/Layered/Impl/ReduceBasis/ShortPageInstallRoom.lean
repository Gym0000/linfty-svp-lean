import LinftySVP.Layered.Impl.ReduceBasis.ShortPageSelectedChild
import LinftySVP.Layered.Impl.ReduceBasis.KernDualPageMath

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
open Algorithm Structured Kit ArrayKernel C5 MV SlideSteps SlideMemory Preprocessing FasterSVP.GDD26
open C5.Widths SlideInstall
open private ShortPage.move_limits from LinftySVP.Layered.Impl.ReduceBasis.ShortPageMoveWindow

theorem install_room {c : TourRequest} (v : MoveSite c) (w : Window) (fit : (Placements.pageBudget c.a c.fp 0).fits w) :
    let l := v.primalFrame.child
    LLL.limit l.work c.a.n v.r < w.hi ∧ LLL.limit l.work v.r v.r < w.hi ∧
    LLL.limit l.work c.a.n (v.r-1) < w.hi ∧ SlideBlock.limit l.work c.a.n v.r (v.r-1)<w.hi := by
  intro l
  let N := c.a.n
  let p := v.primalFrame.cp
  let r := v.r
  have rn : r≤N := (Nat.le_add_left ..).trans (v.inside.trans (Nat.sub_le ..))
  have an := (Nat.sub_le r 1).trans rn
  let rm := SlideArena.room c.layout v.past v.recordPrefix
  have off := query_offset c.reach c.j c.large c.fp c.high v.past v.r v.dual rn rm
  change queryBase c.layout v.past v.r v.dual rm ≤ _ at off
  rw [←(primalFrame_work c.layout v.past v.r v.dual rm)] at off
  let X := c.a.n+c.a.S+2
  have hx : 2≤X := by dsimp [X]; omega
  have Nle : N≤X := by dsimp [N,X]; omega
  have pad : 96+240*(N+2)^2 ≤ X^1901 := by c5_matrix_bound hx
  have cap := (nested_room_degree c.a.n c.a.S c.fp p _ 1901 (by decide) off
    (pad.trans (Nat.le_mul_of_pos_left _ (by positivity : 0<3^c.a.n)))).trans fit.1
  have layout : l.work = p+96+r*r+2*(r*r)+2*(N*r)+2*(N*(r-1))+2*((r-1)*(r-1))+2*(r*r) := rfl
  have upper : l.work+100*(N+2)^2 ≤ w.hi := by
    change p+(96+240*(N+2)^2) ≤ w.hi at cap
    nlinarith only [layout,(Nat.mul_le_mul rn rn),(Nat.mul_le_mul_left N rn),(Nat.mul_le_mul an an),(Nat.mul_le_mul_left N an),cap]
  have maxDims (m d t : ℕ) (hm : m≤N) (hd : d≤N) (ht : t≤N) :
      LLL.limit l.work m d < w.hi ∧ SlideBlock.limit l.work m d t < w.hi := by
    have lim := ShortPage.move_limits l.work hm hd ht
    exact ⟨lim.1.trans_le upper,lim.2.trans_le upper⟩
  exact ⟨(maxDims N r (r-1) le_rfl rn an).1,(maxDims r r r rn rn rn).1,(maxDims N (r-1) r le_rfl an rn).1,
    (maxDims N r (r-1) le_rfl rn an).2⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.ShortPage
