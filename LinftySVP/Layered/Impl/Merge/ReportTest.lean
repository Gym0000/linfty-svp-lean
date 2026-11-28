import LinftySVP.Layered.Impl.Merge.Bank
import LinftySVP.Layered.Impl.Merge.DrawPinned
import LinftySVP.Layered.Impl.Merge.RandomBranch

/-! Non-setup mergeTest: descend to the numbered right occurrence, fetch its
actual row, check both half-open boxes, then run the bounded retention draw
only on a geometrically eligible pair. -/
noncomputable section
namespace LinftySVP.Layered.Main.Impl.Merge.ReportTest
open Algorithm Structured Kit Model
open scoped Classical

def writes := Lookup.writes ∪ Geometry.writes ∪ DrawPinned.writes
def law (A : Instance) (x y : Vec A.n) : PMF (Answer Bool) :=
  if eligible A.R.value A.r.value x y then (bernoulli (q A.n) (attempts A.n A.a.S)).value else PMF.pure (.ok false)
def bound (A : Instance) := 65*A.n+Draw.bound A.a+29

private def afterSkip {α : Type} {w : Window} {m : Memory} {t K} {μ : PMF α} {read : Memory → α} {post : Memory → Prop}
    (e : Prime.Execution w t m K μ read post) : Prime.Execution w (.seq t .skip) m K μ read post := by
  let last (u : Memory) (h : post u) := Prime.Execution.deterministic (Steps.skip w u) read post h (read u) rfl
  simpa only [Nat.add_zero,PMF.bind_pure] using e.seq (g := fun a => PMF.pure a) last

theorem execute (A : Instance) {red} (call : A.callable red) (sz : A.size) (m : Memory) (live : Bank.Live A m)
    (table : A.table m) (x : Vec A.n) (p rank : ℕ) (id : A.Y.ID) (position : (A.idsFor x)[rank]? = some id)
    (leftRow : Key.Row m p x) (rightRow : Key.Row m (A.right+id.val*(2*A.n)) (A.Y.value id))
    (left : m 55 = p) (lp : 256 < p) (lr : p+2*A.n ≤ A.w.hi) (rankReg : m 69 = rank)
    (key : m 67 = ((Search.InternalWork.queryBounds (ternary A.R.value) x).code.val : ℕ))
    (phase : m 65 = 0) (status : m 66 = 0)
    (xw : ∀ i, Coordinates.Width (x i) (WireFacts.B A.a))
    (yw : ∀ i, Coordinates.Width (A.Y.value id i) (WireFacts.B A.a)) :
    Nonempty (Prime.Execution A.w Machine.test m (bound A) (law A x (A.Y.value id)) Draw.read
      (fun z => SameOutside writes m z ∧ z 70 = (A.right+id.val*(2*A.n) : ℕ) ∧
        z 3 = Retention.flag (Draw.read z) ∧ z 66 = Retention.stop (Draw.read z))) := by
  have fit := A.req.listsFit_of_domain red call.1
  obtain ⟨upper,_,_,_,_,layout,room⟩ := A.split sz fit.2
  have bankOK : ctl < A.w.hi := by change 256 < _; omega
  have rr : A.right+A.ys.length*(2*A.n) ≤ A.w.hi := layout.2.2.2.2.1
  have aboveR : 256 < A.right := by dsimp [Instance.right,Empty.rightAddr,Empty.leftAddr]; omega
  let rp := A.right+id.val*(2*A.n)
  have e := Bank.lookup live.pins rank _ rankReg key
  obtain ⟨v,i,fetch,ic,f,ptr⟩ := Lookup.occurrence_steps A.Y (ternary A.R.value) x rank id position A.w m A.base A.offsets A.ids A.right
    (2*A.n) table e layout (by (dsimp [Instance.base,Instance.b,Frame.start]; omega)) room
  have constants := Bank.radii live.pins
  have radius : Geometry.Radii v A.r A.R := ⟨(f 12 (by decide)).trans constants.zero,(f 13 (by decide)).trans constants.one,
    (f 51 (by decide)).trans constants.num,(f 52 (by decide)).trans constants.den,(f 53 (by decide)).trans constants.bigNum,
    (f 54 (by decide)).trans constants.bigDen⟩
  have held {j : ℕ} (high : 256 < j) := f j (by
    have tiny : Lookup.writes ⊆ Finset.range 257 := by decide
    intro h; have := Finset.mem_range.mp (tiny h); omega)
  have inside : rp+2*A.n ≤ A.w.hi := by
    have h := Nat.mul_le_mul_right (2*A.n) id.isLt
    rw [Nat.succ_mul] at h
    change id.val*(2*A.n)+2*A.n ≤ A.ys.length*(2*A.n) at h
    dsimp [rp]; omega
  have bounds := (WireFacts.payload_width call.2).1
  have lev := (WireFacts.scale call.1).2
  have a := WireFacts.radius_size A.a A.d.ell A.level (by omega) bounds.1 bounds.2
  have b := WireFacts.radius_size A.a A.d.ell (A.level+1) (by omega) bounds.1 bounds.2
  obtain ⟨u,j,geom,jc,g,flag⟩ := Geometry.steps A.r A.R x (A.Y.value id) (WireFacts.B A.a) p rp radius
    (fun k => ⟨(held (by omega)).trans (leftRow k).num,(held (by omega)).trans (leftRow k).den⟩)
    (fun k => ⟨(held (by dsimp [rp]; omega)).trans (rightRow k).num,(held (by dsimp [rp]; omega)).trans (rightRow k).den⟩)
    ((f 55 (by decide)).trans left) ptr ((f 40 (by decide)).trans (live.pins 40 (by decide))) lp (by dsimp [rp]; omega)
    lr inside xw yw ⟨a.1,a.2,b.1,b.2⟩ (WireFacts.wide A.a sz)
  let D := Lookup.writes ∪ Geometry.writes
  have both : SameOutside D m u := (f.mono Finset.subset_union_left).trans (g.mono Finset.subset_union_right)
  have rightPtr : u 70 = (rp:ℤ) := (g 70 (by decide)).trans ptr
  let Q (z : Memory) := SameOutside writes m z ∧ z 70 = (rp:ℤ) ∧ z 3 = Retention.flag (Draw.read z) ∧ z 66 = Retention.stop (Draw.read z)
  let entry := law A x (A.Y.value id)
  have choice : Nonempty (Prime.Execution A.w (.ifPos 3 Machine.retention .skip) u (Draw.bound A.a+3) entry Draw.read Q) := by
    by_cases hit : eligible A.R.value A.r.value x (A.Y.value id)
    · have yes : u 3 = 1 := by simpa only [ite_eq_left hit] using flag
      have lit : bits (1:ℤ) ≤ (A.w.env 0).width := Rank.address_word A.w (by change 256 < _ at bankOK; omega : 1 ≤ A.w.hi)
      have one := (both 13 (by decide)).trans (live.pins 13 (by decide))
      have md := (both 49 (by decide)).trans (live.pins 49 (by decide))
      have cw := (both 50 (by decide)).trans (live.pins 50 (by decide))
      have trials := (both 47 (by decide)).trans (live.pins 47 (by decide))
      have numerator := (both 48 (by decide)).trans (live.pins 48 (by decide))
      have dw : bits (m 49) ≤ _ := live.widths 49 (by decide)
      have nw : bits (m 48) ≤ _ := live.widths 48 (by decide)
      rw [live.pins 49 (by decide)] at dw; rw [live.pins 48 (by decide)] at nw
      let draw := DrawPinned.execution A.a A.w u (by change 256 < _ at bankOK; omega) sz.2 one md cw trials numerator dw nw
      let actual := Prime.Execution.ifTrue 3 (by change 0 < u 3; omega) bankOK (yes ▸ lit) draw .skip
      have post (z : Memory) (h : SameOutside DrawPinned.writes u z ∧ z 3 = Retention.flag (Draw.read z) ∧ z 66 = Retention.stop (Draw.read z)) :
          Q z := ⟨(both.mono Finset.subset_union_left).trans (h.1.mono Finset.subset_union_right),(h.1 70 (by decide)).trans rightPtr,h.2⟩
      exact ⟨by simpa only [entry,law,ite_eq_left hit] using actual.weaken (by omega : 1+Draw.bound A.a ≤ Draw.bound A.a+3) post⟩
    · have no : u 3 = 0 := by simpa only [ite_eq_right hit] using flag
      have path := Steps.ifFalse (r := (3:Machine.Reg)) (a := Machine.retention) (m := u)
        (by change ¬ 0 < u 3; omega) bankOK (no ▸ Nat.zero_le _) (Steps.skip A.w u)
      let z := u.update ctl 1
      have zero := (both 66 (by decide)).trans status
      have code : Draw.read z = .ok false := by simp [z,Draw.read,show ctl=256 from rfl,Finsupp.update_apply,no,zero]
      have post : Q z := ⟨(both.mono Finset.subset_union_left).update (by decide) _,
        by simpa [z,show ctl=256 from rfl,Finsupp.update_apply] using rightPtr,
        by rw [code]; simpa [z,show ctl=256 from rfl,Finsupp.update_apply,Retention.flag] using no,
        by rw [code]; simpa [z,show ctl=256 from rfl,Finsupp.update_apply,Retention.stop] using zero⟩
      let det := Prime.Execution.deterministic path Draw.read Q post (.ok false) code
      exact ⟨by simpa only [entry,law,ite_eq_right hit] using det.weaken (by omega : 3 ≤ Draw.bound A.a+3) (fun _ h => h)⟩
  let tail := Prime.Execution.before fetch (Prime.Execution.before geom (afterSkip choice.some))
  have h : ∀ z, Q z → Q (z.update ctl 1) := by
    intro z st
    have dec : Draw.read (z.update ctl 1) = Draw.read z := by simp [Draw.read,Finsupp.update_apply,show ctl=256 from rfl]
    exact ⟨st.1.update (by decide) 1,by simpa [Finsupp.update_apply,show ctl=256 from rfl] using st.2.1,
      by rw [dec]; simpa [Finsupp.update_apply,show ctl=256 from rfl] using st.2.2.1,
      by rw [dec]; simpa [Finsupp.update_apply,show ctl=256 from rfl] using st.2.2.2⟩
  let closed := RandomBranch.ifFalse 65 (by change ¬ 0 < m 65; omega) bankOK (phase ▸ Nat.zero_le _)
    (Machine.chain [Machine.buildBuckets,Machine.buildLayers,Machine.set 3 0]) tail h
    (fun z _ => by simp [Draw.read,Finsupp.update_apply,show ctl=256 from rfl])
  have charge (n i j b : ℕ) (first : i ≤ 24*n+16) (second : j ≤ 41*n+7) :
      3+(i+(j+(b+3))) ≤ 65*n+b+29 := by omega
  exact ⟨closed.weaken (charge A.n i j (Draw.bound A.a) ic jc) (fun _ pr => pr)⟩

end LinftySVP.Layered.Main.Impl.Merge.ReportTest
