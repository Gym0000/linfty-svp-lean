import LinftySVP.Layered.Enumeration.Impl.Terminal.V2.Code
import LinftySVP.Layered.Impl.Basic.Call

/-! # Abstract child calls as raw-memory transitions

A call component whose enter/child/leave law is only known through its
contract is turned into a uniform simulation between the raw staged and
resumed memories of the caller. The component may live in a larger pricing
window `E` than the caller's packet window `w`. The caller's unused spill page
(`Gap`) keeps its exact contents. An optional side heap `J` (the journal) is
consumed by the child and replaced by `J' y`. -/

noncomputable section
namespace LinftySVP.Layered.Enumeration.Impl.Terminal.V2

open Algorithm Structured LinftySVP.Layered.Main Main.Impl.Kit Main.Impl.Basic

/-- Side heaps that never own a register or control cell. -/
def High (J : HProp) : Prop := ∀ h, J h → ∀ i, i < 258 → h i = none

theorem stage_side {w c : Window} {X Pk J : HProp} (hJ : High J) {h : Heap}
    (hs : (staged w c (X ∗ Pk) ∗ J) h) (pk0 : ∀ r, Pk r → r 0 = none) :
    staged w c ((X ∗ J) ∗ Pk) h := by
  obtain ⟨l,r,⟨h7,h8,h0,inner⟩,hr,dis,rfl⟩ := hs
  have r0 := hJ r hr 0 (by decide)
  refine ⟨by simp [h7],by simp [h8],by simp [h0],?_⟩
  obtain ⟨x,p,hx,hp,dxp,exp⟩ := inner
  have p0 := pk0 p hp
  -- pointwise description of `l` away from cell 0
  have at_ : ∀ i, i ≠ 0 → l i = (x i).or (p i) := fun i i0 => by
    have := congrFun exp i
    rwa [Function.update_of_ne i0] at this
  have at0 : (x 0).or (p 0) = some (c.ptr : ℤ) := by
    have := congrFun exp 0
    rw [Function.update_self] at this
    exact this.symm
  have upd : Function.update (fun a => (l a).or (r a)) 0 (some (c.ptr : ℤ)) =
      fun a => ((x a).or (r a)).or (p a) := by
    funext i
    by_cases i0 : i = 0
    · subst i0
      rw [Function.update_self, r0, p0, Option.or_none]
      rw [p0] at at0
      simpa using at0.symm
    · rw [Function.update_of_ne i0, at_ i i0]
      have li := dis i
      rw [at_ i i0] at li
      rcases dxp i with xi | pi
      · rw [xi] at li ⊢
        rcases li with li | ri
        · rw [show p i = none by simpa using li]; cases r i <;> rfl
        · rw [ri]; cases p i <;> rfl
      · rw [pi] at li ⊢; cases x i <;> cases r i <;> rfl
  rw [upd]
  refine ⟨fun a => (x a).or (r a),p,⟨x,r,hx,hr,?_,rfl⟩,hp,?_,rfl⟩
  · intro i
    by_cases i0 : i = 0
    · exact Or.inr (i0 ▸ r0)
    · rcases dis i with li | ri
      · rw [at_ i i0] at li
        left
        cases hx' : x i
        · rfl
        · rw [hx'] at li; cases li
      · exact Or.inr ri
  · intro i
    rcases dxp i with xi | pi
    · by_cases i0 : i = 0
      · exact Or.inr (i0 ▸ p0)
      · rcases dis i with li | ri
        · rw [at_ i i0, xi] at li
          exact Or.inr (by simpa using li)
        · left; show (x i).or (r i) = none; rw [xi, ri]; rfl
    · exact Or.inr pi

private theorem or_swap (a b c : Option ℤ) (ab : a = none ∨ b = none)
    (abc : (a.or b) = none ∨ c = none) : (a.or b).or c = (a.or c).or b := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem or_none_left {a b : Option ℤ} (h : (a.or b) = none) : a = none ∧ b = none := by
  cases a <;> cases b <;> simp_all

theorem resume_side {site : Main.Site} {w c : Window} {Y Pk J : HProp} (hJ : High J)
    (untested : site.testsTag = false) (pk0 : ∀ r, Pk r → r 0 = none) {h : Heap}
    (hs : resumed site w c ((Y ∗ J) ∗ Pk) h) : (resumed site w c (Y ∗ Pk) ∗ J) h := by
  obtain ⟨⟨h0,inner⟩,flag,h3,hflag⟩ := hs
  obtain ⟨yr,p,⟨y,r,hy,hr,dyr,rfl⟩,hp,dyrp,e⟩ := inner
  have r0 := hJ r hr 0 (by decide)
  have at_ : ∀ i, i ≠ 0 → h i = ((y i).or (r i)).or (p i) := fun i i0 => by
    have := congrFun e i
    rwa [Function.update_of_ne i0] at this
  have y0 : y 0 = some (c.ptr : ℤ) := by
    have := congrFun e 0
    rw [Function.update_self] at this
    simpa [r0, pk0 p hp] using this.symm
  let l : Heap := Function.update (fun a => (y a).or (p a)) 0 (some (w.ptr : ℤ))
  refine ⟨l,r,⟨⟨by simp [l],?_⟩,flag,?_,?_⟩,hr,?_,?_⟩
  · have back : Function.update l 0 (some (c.ptr : ℤ)) = fun a => (y a).or (p a) := by
      funext i
      by_cases i0 : i = 0
      · subst i0; simp [l, y0]
      · simp [l, Function.update_of_ne i0]
    rw [back]
    refine ⟨y,p,hy,hp,?_,rfl⟩
    intro i
    rcases dyrp i with a | b
    · exact Or.inl (or_none_left a).1
    · exact Or.inr b
  · have := at_ 3 (by decide)
    rw [hJ r hr 3 (by decide)] at this
    simp only [l, Function.update_of_ne (show (3:ℕ) ≠ 0 by decide)]
    rw [← h3, this]
    cases y 3 <;> rfl
  · simpa [untested] using hflag
  · intro i
    by_cases i0 : i = 0
    · exact Or.inr (i0 ▸ r0)
    · simp only [l, Function.update_of_ne i0]
      rcases dyr i with a | b
      · rcases dyrp i with c' | d
        · exact Or.inr (or_none_left c').2
        · left; rw [a, d]; rfl
      · exact Or.inr b
  · funext i
    by_cases i0 : i = 0
    · subst i0; simp [l, h0, r0]
    · simp only [l, Function.update_of_ne i0]
      rw [at_ i i0]
      exact or_swap _ _ _ (dyr i) (dyrp i)

theorem High.sep {P Q : HProp} (hp : High P) (hq : High Q) : High (P ∗ Q) := by
  rintro _ ⟨l,r,hl,hr,_,rfl⟩ i hi
  simp [hp l hl i hi, hq r hr i hi]

theorem High.array {p : ℕ} (xs : List ℤ) (hp : 257 < p) : High (IsArray p xs) := by
  intro h hh i hi
  rw [hh]
  simp [Heap.slice, cellRange]
  omega

theorem High.point {p : ℕ} (v : ℤ) (hp : 257 < p) : High (p ↦ₕ v) := by
  intro h hh i hi
  rw [show h = _ from hh]
  simp [Heap.slice]
  omega

theorem High.junk {p : ℕ} (k : ℕ) (hp : 257 < p) : High (Junk p k) := by
  rintro h ⟨v,rfl⟩ i hi
  simp [Heap.slice, cellRange]
  omega

theorem High.parked {w c : Window} (ps saved : List ℤ) (hc : 258 < c.ptr) :
    High (Parked w c ps saved) := by
  have := w.above
  exact (High.array _ (by omega)).sep ((High.array _ (by omega)).sep (High.point _ (by omega)))

theorem sep_swap (J G F : HProp) : J ∗ (G ∗ F) = G ∗ (J ∗ F) := by
  rw [← sep_assoc, sep_comm J G, sep_assoc]

private theorem gap_read {w c : Window} {ps : List ℤ} {k : ℕ} {m u : Memory} {Q : HProp}
    (h : holds (Gap w c ps k m ∗ Q) u) : ∀ i ∈ gapCells w c ps k, u i = m i := by
  intro i hi
  exact holds_read (holds_left h) (fun l hl => by rw [show l = _ from hl]; simp [Heap.slice, hi])

end LinftySVP.Layered.Enumeration.Impl.Terminal.V2
