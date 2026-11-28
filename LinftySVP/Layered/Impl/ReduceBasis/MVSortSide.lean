import LinftySVP.Layered.Impl.ReduceBasis.MVSortTransfer

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
open Algorithm Structured Kit C5 ArrayKernel
set_option maxRecDepth 5000

def chooseRegs : Finset ℕ := locals 100 ∪ {215,218,221,222}
def choiceWrites (dst : ℕ) := chooseRegs∪Finset.Ico dst (dst+3)
def sidePtr (b : Bool) := if b then lp else rp
def sideIndex (b : Bool) := if b then left else right

structure Cursors (v : Memory) (p a b q : ℕ) : Prop where
  source : v src.val=(p : ℤ)
  l : v left.val=(a : ℤ)
  r : v right.val=(b : ℤ)
  dest : v wp.val=(q : ℤ)
  constants : Literals v

structure Merged (v : Memory) (q a b : ℕ) (x : Key) : Prop where
  data : Record v q x
  l : v left.val=(a : ℤ)
  r : v right.val=(b : ℤ)

theorem Merged.reset {v q a b x} (h : Merged v q a b x) (high : 257<q) : Merged (v.update ctl 1) q a b x :=
  let f := (SameOutside.refl ({ctl} : Finset ℕ) v).update (by decide : ctl∈({ctl} : Finset ℕ)) 1
  ⟨h.data.keep f (by intro i _; simp [show ctl=256 from rfl]; omega),(f _ (by decide)).trans h.l,(f _ (by decide)).trans h.r⟩

theorem Cursors.keep {m u p a b q D} (h : Cursors m p a b q) (f : SameOutside D m u)
    (safe : ∀ i∈({44,45,46,204,215,218,223} : Finset ℕ),i∉D) : Cursors u p a b q :=
  ⟨(f _ (safe _ (by decide))).trans h.source,(f _ (safe _ (by decide))).trans h.l,(f _ (safe _ (by decide))).trans h.r,
   (f _ (safe _ (by decide))).trans h.dest,(f _ (safe _ (by decide))).trans h.constants.1,
   (f _ (safe _ (by decide))).trans h.constants.2.1,(f _ (safe _ (by decide))).trans h.constants.2.2⟩

theorem Record.bank {v u p k D} (h : Record v p k) (hi : 257<p) (f : SameOutside D v u) (small : D⊆Finset.Ico 10 257) :
    Record u p k := h.keep f (by intro i _ x; have := small x; simp at this; omega)

def firstIndex (side : Bool) (a b : ℕ) := if side then a else b
def nextLeft (side : Bool) (a : ℕ) := if side then a+1 else a
def nextRight (side : Bool) (b : ℕ) := if side then b else b+1

theorem side_transfer (side : Bool) {m p a b q k} (h : Cursors m p a b q) (high : 257<p) (qh : 257<q)
    (ptr : m (sidePtr side).val=(atRecord p (firstIndex side a b) : ℤ)) (v : Record m (atRecord p (firstIndex side a b)) k)
    (sep : atRecord p (firstIndex side a b)+3≤q ∨ q+3≤atRecord p (firstIndex side a b)) :
    ∃ u, Physical (transfer (sidePtr side) (sideIndex side)) m u ∧ SameOutside (choiceWrites q) m u ∧
      Merged u q (nextLeft side a) (nextRight side b) k := by
  have idx : m (sideIndex side).val=(firstIndex side a b : ℤ) := by cases side <;> first | exact h.l | exact h.r
  obtain ⟨u,go,f,data,num⟩ := transfer_path (sidePtr side) (sideIndex side) _ q _ k m
    (by cases side <;> decide) (by cases side <;> decide) (by dsimp [atRecord]; omega) qh sep ptr h.dest idx h.constants v
  refine ⟨u,go,f.mono (Finset.union_subset_union (by (cases side <;> decide)) (by rfl)),data,?_,?_⟩
  · cases side
    · exact (f left.val (by simp [sideIndex,transferRegs,lp,rp,left,right]; omega)).trans h.l
    · exact num
  · cases side
    · exact num
    · exact (f right.val (by simp [sideIndex,transferRegs,lp,rp,left,right]; omega)).trans h.r

theorem side_copy (side : Bool) {m p a b q k} (h : Cursors m p a b q) (high : 257<p) (qh : 257<q)
    (v : Record m (atRecord p (firstIndex side a b)) k)
    (sep : atRecord p (firstIndex side a b)+3≤q ∨ q+3≤atRecord p (firstIndex side a b)) :
    ∃ u, Physical (if side then copyL else copyR) m u ∧ SameOutside (choiceWrites q) m u ∧
      Merged u q (nextLeft side a) (nextRight side b) k := by
  have idx : m (sideIndex side).val=(firstIndex side a b : ℤ) := by cases side <;> first | exact h.l | exact h.r
  obtain ⟨c,prep,fr,ptr⟩ := address_path (sidePtr side) src (sideIndex side) m p _ h.source idx
    (by decide) (by cases side <;> decide)
  have hc := h.keep fr (by cases side <;> decide)
  have vc := v.bank (by dsimp [atRecord]; omega) fr (by cases side <;> decide)
  obtain ⟨u,go,cu,ans⟩ := side_transfer side hc high qh ptr vc sep
  have narrow : ({48,(sidePtr side).val} : Finset ℕ)⊆chooseRegs := by cases side <;> decide
  exact ⟨_,by cases side <;> exact prep.seq go,(fr.mono (narrow.trans Finset.subset_union_left)).trans cu,ans⟩

end LinftySVP.Layered.Main.Impl.ReduceBasis.MV.Sort
