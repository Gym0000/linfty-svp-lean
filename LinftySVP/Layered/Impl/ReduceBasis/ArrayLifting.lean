import LinftySVP.Layered.Impl.ReduceBasis.ArrayBanks
import LinftySVP.Layered.Impl.ReduceBasis.ArrayCells

namespace LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
open Algorithm Structured Kit

theorem Layout.background_inc {K} (l : Layout K) (h : Headers) (a : Grid K) {b c : Store}
    (rest : ∀ i, (∀ f, l.physical f≠i) → ∀ z, b i=some z → c i=some z) :
    Included ((l.withBG b).store h a) ((l.withBG c).store h a) := by
  classical
  intro i z hx
  by_cases ex : ∃ f, l.physical f=i
  · obtain ⟨f,rfl⟩ := ex
    have get (b : Store) : (l.withBG b).store h a (l.physical f)=fieldValue h a f := by
      have eq : (l.withBG b).physical f=l.physical f := by cases f <;> rfl
      rw [← eq,(l.withBG _).get]
    exact (get c).trans ((get b).symm.trans hx)
  · have hole (b : Store) : (l.withBG b).store h a i=ArrayKernel.finish b i := by
      have no : ¬∃ f, (l.withBG b).physical f=i := by
        rintro ⟨f,hf⟩; apply ex; exact ⟨f,by cases f <;> exact hf⟩
      simp only [store,dite_eq_right no]; rfl
    rw [hole b] at hx; rw [hole c]
    by_cases ht : i∈temps
    · simp [ArrayKernel.finish,ht] at hx
    · simpa [ArrayKernel.finish,ht] using rest i (fun f e => ex ⟨f,e⟩) z (by simpa [ArrayKernel.finish,ht] using hx)

theorem Layout.hole {K} (l : Layout K) (h : Headers) (a : Grid K) (i : ℕ) (no : ¬ ∃ f, l.physical f=i) :
    l.store h a i=ArrayKernel.finish l.background i := by unfold Layout.store; rw [dite_eq_right no]

theorem Layout.banks_external {K J} (l : Layout K) (r : Layout J) (sep : ∀ k j, l.addr k+1 < r.addr j)
    (h : Headers) (a : Grid K) (b : Grid J) :
    (l.banks r sep).store h (Sum.elim a b)=(l.withBG (r.store (fun _ => none) b)).store h a := by
  classical
  rw [l.banks_store]
  have atPublic (h₁ h₂ : Headers) (i : ℕ) (miss : ∀ f, l.physical f≠i) :
      r.store h₁ b i=r.store h₂ b i := by
    by_cases e : ∃ f, r.physical f=i
    · obtain ⟨f,rfl⟩ := e
      rw [r.get,r.get]; cases f with
      | port p => exact False.elim (miss (.port p) rfl)
      | num k | den k => rfl
    · simp only [Layout.store,dite_eq_right e]
  funext i
  by_cases e : ∃ f, l.physical f=i
  · obtain ⟨f,rfl⟩ := e
    have get (h' : Headers) : (l.withBG (r.store h' b)).store h a (l.physical f)=fieldValue h a f := by
      have eq : (l.withBG (r.store h' b)).physical f=l.physical f := by cases f <;> rfl
      rw [← eq,(l.withBG _).get]
    rw [get,get]
  · have get (h' : Headers) : (l.withBG (r.store h' b)).store h a i=r.store h' b i := by
      have no : ¬ ∃ f, (l.withBG (r.store h' b)).physical f=i := by
        rintro ⟨f,hf⟩; apply e; exact ⟨f,by cases f <;> exact hf⟩
      have hole := (l.withBG (r.store h' b)).hole h a i no
      exact hole.trans (congrFun (r.finish h' b) i)
    rw [get,get,atPublic h (fun _ => none) i (fun f hit => e ⟨f,hit⟩)]

theorem liftLeft {K J t h h' a a'} (l : Layout K) (r : Layout J) (sep : ∀ k j, l.addr k+1 < r.addr j)
    (b : Grid J) (family : ∀ bg, Nonempty (Path t ((l.withBG bg).store h a) ((l.withBG bg).store h' a'))) :
    Nonempty (Path t ((l.banks r sep).store h (Sum.elim a b)) ((l.banks r sep).store h' (Sum.elim a' b))) := by
  rw [l.banks_external,l.banks_external]; exact family _

theorem headers_inc {K} (l : Layout K) (a : Grid K) {h h' : Headers}
    (inc : ∀ p z, h p=some z → h' p=some z) : Included (l.store h a) (l.store h' a) := by
  classical
  intro i z hz
  by_cases e : ∃ f, l.physical f=i
  · obtain ⟨f,rfl⟩ := e
    rw [l.get] at hz ⊢
    cases f with
    | port p => exact inc p z hz
    | num k | den k => exact hz
  · simpa only [Layout.store,dite_eq_right e] using hz

end LinftySVP.Layered.Main.Impl.ReduceBasis.ArrayKernel
