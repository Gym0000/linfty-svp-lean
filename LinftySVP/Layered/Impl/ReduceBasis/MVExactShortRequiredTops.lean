import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelSites
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortFuelReserve
import LinftySVP.Layered.Impl.ReduceBasis.MVExactShortRunVisits
import LinftySVP.Layered.Impl.ReduceBasis.ShortPageTourAsk

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
open Algorithm Structured Kit ArrayKernel C5 SlideShort SlideInner ShortPage Preprocessing FasterSVP.GDD26

private theorem addressBounds (p m r : ℕ) (pos : 0<r) :
    let cap := p+64*2^r*(m+r+2)^2
    Kern3.addressTop (BasicPreparation.scratch p m r) m r ≤ cap ∧
    Kern3.addressTop (SlideInstall.bufferStart (p+96) m r) m (r-1) ≤ cap ∧
    ∀ a ≤ p, Kern3.addressTop a m r ≤ cap := by
  intro cap
  let n := m+r
  let K := (n+2)^2
  have mr : m ≤ n := Nat.le_add_right .. 
  have rr : r ≤ n := Nat.le_add_left ..
  have one := Nat.one_le_pow r 2 (by decide)
  have room : p+64*K ≤ cap := by
    dsimp only [cap,K,n]
    gcongr
    omega
  have raw (a k : ℕ) (hk : k≤n) : Kern3.addressTop a m k ≤ a+30*K+5 := by
    have lim := SlideInstall.lllEnd a mr hk
    have cache : LLL.cacheBase a m k ≤ LLL.limit a m k := Nat.le_add_right ..
    apply max_le <;> dsimp only [K] <;> omega
  have dense : SlideInstall.bufferStart (p+96) m r ≤ p+96+12*K := SlideInstall.buffers_le (p+96) mr rr
  have product : m*r ≤ K := by dsimp [K,n]; nlinarith
  have padding : 101 ≤ 22*K := by dsimp only [K]; nlinarith only [show 1≤n by omega]
  refine ⟨(raw _ _ rr).trans (le_trans ?_ room),
    (raw _ _ ((Nat.sub_le r 1).trans rr)).trans (le_trans ?_ room),?_⟩
  · dsimp only [BasicPreparation.scratch]; omega
  · omega
  · intro a ha
    exact (raw a r rr).trans ((by omega : a+30*K+5≤p+64*K).trans room)

/-- The scratch addresses are the actual query frame and the nested install
frame used on either side of a move. The zero-column tail keeps its cache. -/
theorem short_nested_required {m d r} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (child : ℕ) (high : 257<child) (H : Mat m r)
    (hit : SlideHistory.record (@basicMV) H ∈ (shortVia (@basicMV) D (half d)).calls)
    (past : List Query) (side : Bool) :
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    ∀ rm : SlideArena.OneRoom l past r,
      let p := queryBase l past r side rm
      let A := applyChange H (completion (basicMV H).out)
      let T := C5.block A 1 (r-1)
      Kern3.requiredTop (BasicPreparation.scratch p m r) H ≤ (shortBudget₂ child D).top ∧
      Kern3.requiredTop (primalFrame l past r side rm).child.work T ≤ (shortBudget₂ child D).top := by
  intro l rm p A T
  let q := SlideHistory.record (@basicMV) H
  have hr : r ≤ half d := (short_query_shape D large ad q hit).2.1
  have room := (short_basic_room D child high ad hr past side rm).trans (shortBudget₂_covers child D).1
  obtain ⟨first,second,_⟩ := addressBounds p m r (short_query_shape D large ad q hit).2.2.positive
  have eq : (primalFrame l past r side rm).child.work=SlideInstall.bufferStart (p+96) m r :=
    congrArg (fun x => SlideInstall.bufferStart (x+96) m r) (primalFrame_work l past r side rm)
  obtain ⟨fb,ft⟩ := short_query_fuels D large ad q hit
  have roof : shortCells₂ m d (width D) ≤ (shortBudget₂ child D).top := Nat.le_add_left .. 
  exact ⟨max_le (first.trans room) (fb.trans roof),max_le (eq ▸ second.trans room) (ft.trans roof)⟩

/-- The projected query after the slide uses the short frame's own work pointer. -/
theorem short_final_required {m d} (D : Mat m d) (large : 4≤d) (ad : SlideOracleV2.Admissible D)
    (child : ℕ) (high : 257<child) :
    let k := half d
    let l := canonical (@basicMV) (Mapped.shortArgs D) child high
    let H := projected (@basicMV) D k
    Kern3.requiredTop (BasicPreparation.scratch l.work m k) H ≤ (shortBudget₂ child D).top := by
  intro k l H
  let q := SlideHistory.record (@basicMV) H
  have hit : q ∈ (shortVia (@basicMV) D k).calls := by
    rw [SlideShort.model]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have geom := (short_layout_room D child high ad).trans (shortBudget₂_covers child D).1
  change l.work+672+100*(m+d+2)^2+64*2^k*(m+d+2)^2 ≤ _ at geom
  have kd : k ≤ d := (SlideOracleV2.half_range large).2.2
  have dim : 64*2^k*(m+k+2)^2 ≤ 64*2^k*(m+d+2)^2 := by gcongr
  exact max_le ((addressBounds l.work m k (by dsimp only [k,half]; omega)).1.trans (by omega))
    (((short_query_fuels D large ad q hit).1).trans (Nat.le_add_left ..))

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Exact
